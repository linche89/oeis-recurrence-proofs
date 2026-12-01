// Exact integer verification that a scalar recurrence G is a right factor of L.
// No modular arithmetic, interpolation, target sequence, or rational-function gcd.
// Input: order(L), order(G), then coefficient polynomials in increasing S order;
// each polynomial is degree followed by integer coefficients in increasing n order.
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <chrono>
#include <algorithm>
using Z=mpz_class;using P=std::vector<Z>;
void trim(P&a){while(!a.empty()&&a.back()==0)a.pop_back();}
P readpoly(){int d;std::cin>>d;P a(d+1);for(auto&x:a)std::cin>>x;trim(a);return a;}
P mul(const P&a,const P&b){if(a.empty()||b.empty())return {};P c(a.size()+b.size()-1);for(size_t i=0;i<a.size();++i)if(a[i]!=0)for(size_t j=0;j<b.size();++j)if(b[j]!=0)mpz_addmul(c[i+j].get_mpz_t(),a[i].get_mpz_t(),b[j].get_mpz_t());trim(c);return c;}
void add(P&a,const P&b,int sign=1){if(a.size()<b.size())a.resize(b.size());for(size_t i=0;i<b.size();++i)if(sign==1)a[i]+=b[i];else a[i]-=b[i];trim(a);}
P shift(const P&a,unsigned long s){P b;for(auto it=a.rbegin();it!=a.rend();++it){P c(b.size()+1);for(size_t i=0;i<b.size();++i){c[i]+=s*b[i];c[i+1]+=b[i];}c[0]+=*it;trim(c);b=std::move(c);}return b;}
int main(){int m,r;std::cin>>m>>r;if(m<r||r<1)return 3;std::vector<P>L(m+1),G(r+1);for(auto&x:L)x=readpoly();for(auto&x:G)x=readpoly();if(G[r].empty())return 3;
 std::vector<std::vector<P>> V(r,std::vector<P>(r));for(int i=0;i<r;++i)V[i][i]=P{1};std::vector<P>A(r);for(int i=0;i<r;++i)A[i]=L[i];
 auto tic=std::chrono::steady_clock::now();size_t maxdeg=0,maxbits=0;
 for(int k=r;k<=m;++k){std::vector<P> gs(r+1);for(int j=0;j<=r;++j)gs[j]=shift(G[j],k-r);std::vector<P>N(r);
  for(int q=0;q<r;++q){for(int j=0;j<r;++j)add(N[q],mul(gs[j],V[j][q]),-1);A[q]=mul(A[q],gs[r]);add(A[q],mul(L[k],N[q]));}
  for(int j=0;j<r-1;++j)for(int q=0;q<r;++q)V[j][q]=mul(V[j+1][q],gs[r]);V[r-1]=std::move(N);
  for(auto&a:A){if(a.size())maxdeg=std::max(maxdeg,a.size()-1);for(auto&x:a)if(x!=0)maxbits=std::max(maxbits,mpz_sizeinbase(x.get_mpz_t(),2));}
  if(k%20==0||k==m)std::cerr<<"k="<<k<<" maxdeg="<<maxdeg<<" maxbits="<<maxbits<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-tic).count()<<"\n";
 }
 for(int i=0;i<r;++i)if(!A[i].empty()){std::cout<<"FAIL nonzero remainder coordinate "<<i<<" degree "<<A[i].size()-1<<"\n";return 1;}
 std::cout<<"PASS exact common-factor inclusion: L order="<<m<<", G order="<<r<<", integer coefficient remainders all zero; maxdeg="<<maxdeg<<", maxbits="<<maxbits<<"\n";
}
