// Cartier transitions for the balanced four-row count at a small prime p.
// Output: p matrices of size 390 x 390 in row-major bytes, then the numerator.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <utility>
#include <unordered_map>
#include <vector>

using Index = std::array<int,4>;
using SmallPoly = std::map<Index,int>;
#ifndef CARTIER_PRIME
#define CARTIER_PRIME 5
#endif
const int p = CARTIER_PRIME;
static_assert(p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 || p == 23);
const int row_cap=4*(p-1), pair_cap=2*(p-1), row_base=row_cap+1, pair_base=pair_cap+1;

int total(const Index& v) { return std::accumulate(v.begin(),v.end(),0); }
// The fourth exponent is fixed by the two row lengths.
int pair_key(const Index& v) {
    return (v[0]*pair_base+v[1])*pair_base+v[2];
}
Index sorted(Index v) { std::sort(v.begin(),v.end()); return v; }
Index add(Index v, const Index& w) {
    for (int i=0;i<4;++i) v[i]+=w[i];
    return v;
}
std::vector<Index> partitions(int cap) {
    std::vector<Index> out;
    for (int a=0;a<=cap;++a) for(int b=a;b<=cap;++b)
        for (int c=b;c<=cap;++c) for(int d=c;d<=cap;++d)
            out.push_back({a,b,c,d});
    return out;
}

// For one row the denominator is 1 - e2*s^2 - 2e3*s^3 - 3e4*s^4.
// The s-degree equals the total degree in its four colors.
SmallPoly row_power() {
    SmallPoly q={{{0,0,0,0},1}};
    for (int mask=1;mask<16;++mask) {
        Index colors{};
        for(int i=0;i<4;++i) colors[i]=(mask>>i)&1;
        int size=total(colors);
        if(size>=2) q[colors] = p+1-size;
    }
    SmallPoly result={{{0,0,0,0},1}};
    for (int h=0;h<p-1;++h) {
        SmallPoly next;
        for(const auto& [u,x]:result) for(const auto& [v,y]:q) {
            int& entry=next[add(u,v)];
            entry=(entry+x*y)%p;
        }
        result.swap(next);
    }
    return result;
}

// Coefficient of Q^(p-1) with ordered row totals and color totals given.
// Compute by splitting the four identical row factors into two pairs.
class Denominator {
    struct Term { std::array<std::uint8_t,4> exponents; std::uint8_t c; };
    const std::vector<Index>& sums;
    std::vector<std::vector<Term>> terms;
    std::vector<std::vector<std::uint8_t>> coefficients;
    std::unordered_map<std::uint64_t,std::uint8_t> cache;
public:
    explicit Denominator(const std::vector<Index>& s) : sums(s), terms(row_base*row_base),
        coefficients(row_base*row_base,std::vector<std::uint8_t>(pair_base*pair_base*pair_base)) {
        std::vector<std::vector<std::pair<int,int>>> fixed_row(row_base);
        for(auto const& [u,x]:row_power())
            if(x) fixed_row[total(u)].emplace_back(pair_key(u),x);
        for(int r=0;r<row_base;++r) for(int s=r;s<row_base;++s) {
            // Linear Kronecker indices add without carrying for a pair.
            // At most p^3 terms contribute to one coefficient.
            std::vector<std::uint32_t> accum(pair_base*pair_base*pair_base);
            for(auto [i,x]:fixed_row[r]) for(auto [j,y]:fixed_row[s])
                accum[i+j]+=x*y;
            auto& dest=coefficients[row_base*r+s];
            for(size_t i=0;i<accum.size();++i) dest[i]=accum[i]%p;
            if(r!=s) coefficients[row_base*s+r]=dest;
        }
        for(int k=0;k<row_base*row_base;++k)
            for(int a=0;a<=pair_cap;++a) for(int b=0;b<=pair_cap;++b)
                for(int c=0;c<=pair_cap;++c) {
                    int d=k/row_base+k%row_base-a-b-c;
                    if(d<0 || d>pair_cap) continue;
                    Index v={a,b,c,d};
                    int h=coefficients[k][pair_key(v)];
                    if(h) terms[k].push_back({{static_cast<std::uint8_t>(a),static_cast<std::uint8_t>(b),
                        static_cast<std::uint8_t>(c),static_cast<std::uint8_t>(d)},static_cast<std::uint8_t>(h)});
                }
    }
    int coeff(int row_id,int color_id) {
        auto id=static_cast<std::uint64_t>(sums.size())*row_id+color_id;
        auto found=cache.find(id);
        if(found!=cache.end()) return found->second;
        const auto& r=sums[row_id];
        const auto& c=sums[color_id];
        int li=row_base*r[0]+r[1], ri=row_base*r[2]+r[3];
        for(int i=0;i<4;++i) for(int j=i+1;j<4;++j) {
            int idx=row_base*r[i]+r[j];
            if(terms[idx].size()<terms[li].size()) {
                int k=0; while(k==i || k==j) ++k;
                int l=6-i-j-k;
                li=idx; ri=row_base*r[k]+r[l];
            }
        }
        auto const& left=terms[li];
        auto const& right=coefficients[ri];
        int value=0;
        for (auto const& term:left) {
            Index v{}; bool good=true;
            for(int i=0;i<4;++i) {
                v[i]=c[i]-term.exponents[i];
                if(v[i]<0 || v[i]>pair_cap) { good=false; break; }
            }
            if(good) value += term.c*right[pair_key(v)];
        }
        return cache.emplace(id,value%p).first->second;
    }
};

int main(int argc, char** argv) {
    if(argc!=2) return 2;
    auto small=partitions(4), large=partitions(row_cap);
    std::map<Index,int> ids;
    for(size_t i=0;i<large.size();++i) ids[large[i]]=i;
    Denominator den(large);
    int h=small.size();
    std::vector<std::pair<int,int>> states;
    for(int i=0;i<h;++i) for(int j=0;j<h;++j)
        if(total(small[i])==total(small[j])) states.emplace_back(i,j);
    int count=states.size();
    if(count!=390) return 3;
    std::ofstream out(argv[1],std::ios::binary);
    if(!out) return 4;
    for(int digit=0;digit<p;++digit) {
        // For each input orbit, collect the monomials contributing to a
        // fixed output exponent B under extraction of p*B+digit.
        std::vector<std::vector<std::pair<int,int>>> changes(h*h);
        for(int i=0;i<h;++i) for(int j=0;j<h;++j) {
            std::map<int,int> mult;
            Index src=small[j];
            do {
                Index diff{}; bool good=true;
                for(int k=0;k<4;++k) {
                    diff[k]=p*small[i][k]+digit-src[k];
                    if(diff[k]<0 || diff[k]>row_cap) good=false;
                }
                if(good) ++mult[ids.at(sorted(diff))];
            } while(std::next_permutation(src.begin(),src.end()));
            for(auto [id,v]:mult) if(v%p) changes[i*h+j].emplace_back(id,v%p);
        }
        std::vector<std::uint8_t> mat(count*count);
        for (int i=0;i<count;++i) for(int j=0;j<count;++j) {
            auto [b,hout]=states[i]; auto [a,cin]=states[j];
            int v=0;
            for(auto [rid,x]:changes[b*h+a])
                for(auto [cid,y]:changes[hout*h+cin])
                    v+=x*y*den.coeff(rid,cid);
            mat[count*i+j]=v%p;
        }
        out.write(reinterpret_cast<const char*>(mat.data()),mat.size());
    }
    // The initial numerator is product_(i,j)(1+s_i*w_j).
    // Count binary matrices with exactly the indicated labelled margins.
    std::map<std::pair<Index,Index>,int> margins;
    for(int mask=0;mask<65536;++mask) {
        Index a{},c{};
        for(int i=0;i<4;++i) for(int j=0;j<4;++j) if((mask>>(4*i+j))&1) {
            ++a[i]; ++c[j];
        }
        if(sorted(a)==a && sorted(c)==c) ++margins[{a,c}];
    }
    std::vector<std::uint8_t> init;
    for(auto [i,j]:states) init.push_back(margins[{small[i],small[j]}]%p);
    out.write(reinterpret_cast<const char*>(init.data()),init.size());
    if(!out) return 5;
    std::cout<<"Cartier basis size "<<count<<", written "<<p<<" transitions and seed\n";
}
