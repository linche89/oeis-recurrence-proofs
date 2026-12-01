#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <omp.h>

// Exact finite-field evaluation of the definition of A264947.
// Each stored F_ab counts labelled pairs of words with a specified last
// ordered pair (a,b); row exchange gives F_ab=F_ba. Color multiplicities
// are sorted, quotienting only state storage, never the counted objects.
using U=uint32_t;
using V=std::array<U,15>; // ten F's, four last-row marginals, total
struct Block {int a,b,lo,hi; size_t offset;};
struct Level {
  int n, dim;
  std::vector<int64_t> base;
  std::vector<Block> blocks;
  std::vector<V> data;
  explicit Level(int nn):n(nn),dim(nn+3),base(size_t(dim)*dim,-1) {
    size_t sz=0;
    for(int a=0;a<=n/2;++a) for(int b=a;b<=(2*n-a)/3;++b) {
      int lo=std::max(b,n-1-a-b),hi=(2*n-a-b)/2;
      if(lo>hi) continue;
      base[size_t(a)*dim+b]=int64_t(sz)-lo;
      blocks.push_back({a,b,lo,hi,sz});
      sz+=hi-lo+1;
    }
    data.resize(sz);
  }
  size_t index(const std::array<int,4>& c)const {
    return size_t(base[size_t(c[0])*dim+c[1]]+c[2]);
  }
};
inline int pairindex(int a,int b) {
  if(a>b)std::swap(a,b);
  return a*4-a*(a-1)/2+(b-a);
}
inline void totals(V& v,U p) {
  uint64_t total=0;
  for(int a=0;a<4;++a) {
    uint64_t s=0;
    for(int b=0;b<4;++b)s+=v[pairindex(a,b)];
    v[10+a]=s%p; total+=s;
  }
  v[14]=total%p;
}
inline void swapif(int &a,int &b,int &pa,int &pb) {
  if(a>b){std::swap(a,b);std::swap(pa,pb);}
}
inline void sort4(std::array<int,4>& c,std::array<int,4>& perm) {
  swapif(c[0],c[1],perm[0],perm[1]);
  swapif(c[2],c[3],perm[2],perm[3]);
  swapif(c[0],c[2],perm[0],perm[2]);
  swapif(c[1],c[3],perm[1],perm[3]);
  swapif(c[1],c[2],perm[1],perm[2]);
}
U power(U a,uint64_t k,U p) {
  uint64_t v=1;
  while(k){if(k&1)v=v*a%p;a=uint64_t(a)*a%p;k>>=1;}
  return U(v);
}
U coefficient(const Level& l,U p) {
  uint64_t answer=0;
  #pragma omp parallel for reduction(+:answer) schedule(dynamic,16)
  for(size_t bb=0;bb<l.blocks.size();++bb) {
    auto b=l.blocks[bb];uint64_t local=0;
    for(int c=b.lo;c<=b.hi;++c) {
      std::array<int,4> counts={b.a,b.b,c,2*l.n-b.a-b.b-c};
      if(counts[3]>l.n)continue;
      std::array<int,4> complement={l.n-counts[3],l.n-c,l.n-b.b,l.n-b.a};
      int denominator=1,run=1;
      for(int i=1;i<=4;++i) {
        if(i<4&&counts[i]==counts[i-1])++run;
        else {for(int j=2;j<=run;++j)denominator*=j;run=1;}
      }
      int orbit=24/denominator;
      uint64_t q=uint64_t(l.data[b.offset+c-b.lo][14])*l.data[l.index(complement)][14]%p;
      local=(local+q*orbit)%p;
    }
    answer+=local;
  }
  return uint64_t(answer%p)*power(24,p-2,p)%p;
}
int main(int argc,char** argv) {
  if(argc<4){std::cerr<<"usage: two_row_terms N prime output [threads]\n";return 2;}
  int N=std::atoi(argv[1]);U p=std::strtoul(argv[2],nullptr,10);
  int threads=argc>4?std::atoi(argv[4]):4;omp_set_num_threads(threads);
  std::ofstream out(argv[3]);out<<"0 1\n";
  auto begin=std::chrono::steady_clock::now();
  Level prev(1);
  for(auto b:prev.blocks)for(int c=b.lo;c<=b.hi;++c) {
    std::array<int,4> cc={b.a,b.b,c,2-b.a-b.b-c};
    auto &v=prev.data[b.offset+c-b.lo];
    for(int a=0;a<4;++a)for(int z=a;z<4;++z) {
      std::array<int,4> x={0,0,0,0};++x[a];++x[z];
      if(x==cc)v[pairindex(a,z)]=1;
    }
    totals(v,p);
  }
  if(N>=1)out<<"1 "<<coefficient(prev,p)<<'\n';
  for(int n=2;n<=N;++n) {
    Level cur(n);
    #pragma omp parallel for schedule(dynamic,8)
    for(size_t bb=0;bb<cur.blocks.size();++bb) {
      auto block=cur.blocks[bb];
      for(int c=block.lo;c<=block.hi;++c) {
        std::array<int,4> cc={block.a,block.b,c,2*n-block.a-block.b-c};
        auto &v=cur.data[block.offset+c-block.lo];
        for(int a=0;a<4;++a)for(int b=a;b<4;++b) {
          auto source=cc;--source[a];--source[b];
          if(source[a]<0||source[b]<0)continue;
          std::array<int,4> perm={0,1,2,3};sort4(source,perm);
          if(source[3]>n)continue;
          int aa=0,bb=0;
          for(int j=0;j<4;++j){if(perm[j]==a)aa=j;if(perm[j]==b)bb=j;}
          const V &old=prev.data[prev.index(source)];
          int64_t z=int64_t(old[14])-old[10+aa]-old[10+bb]+old[pairindex(aa,bb)];
          if(z<0)z+=2LL*p;if(z>=p)z-=p;
          v[pairindex(a,b)]=U(z);
        }
        totals(v,p);
      }
    }
    U result=coefficient(cur,p);out<<n<<' '<<result<<'\n';
    prev=std::move(cur);
    if(n<=10||n%20==0) {
      out.flush();auto elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count();
      std::cerr<<n<<" "<<result<<" states="<<prev.data.size()<<" elapsed="<<elapsed<<"s\n";
    }
  }
}
