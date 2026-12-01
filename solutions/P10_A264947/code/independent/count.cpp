#include <omp.h>
// Independent count of A264947: total = sum over 4 rows of Smirnov words (length n each, 4 letters)
// with each letter appearing n times overall; a(n) = total/24.
// Row content counts N(c) via DP; G2(d)=sum_{c+c'=d} N(c)N(c'); total=sum_d G2(d)G2(n-d).
// Done mod a prime p given on cmdline, for n=1..NMAX. Output: n total mod p
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef __uint128_t u128;
u64 P;
static inline u64 mm(u64 a,u64 b){return (u128)a*b%P;}
int main(int argc,char**argv){
  P=strtoull(argv[1],0,10); int NMAX=atoi(argv[2]);
  int M=NMAX+1;
  auto idx=[&](int a,int b,int c,int d){return ((a*M+b)*M+c)*M+d;};
  // S[c][last]
  vector<array<u64,4>> S((size_t)M*M*M*M);
  for(auto&x:S) x={0,0,0,0};
  // iterate by total length
  for(int L=1;L<=NMAX;L++){
    for(int a=0;a<=L;a++)for(int b=0;a+b<=L;b++)for(int c=0;a+b+c<=L;c++){int d=L-a-b-c;
      int cc[4]={a,b,c,d};
      array<u64,4> v={0,0,0,0};
      for(int l=0;l<4;l++){ if(cc[l]==0) continue; int pc[4]={a,b,c,d}; pc[l]--;
        if(L==1){v[l]=1;continue;}
        auto &w=S[idx(pc[0],pc[1],pc[2],pc[3])]; u64 s=0; for(int k=0;k<4;k++) if(k!=l){s+=w[k]; if(s>=P)s-=P;} v[l]=s;}
      S[idx(a,b,c,d)]=v;}
  }
  vector<u64> N((size_t)M*M*M*M,0);
  for(size_t i=0;i<N.size();i++){u64 s=0;for(int k=0;k<4;k++){s+=S[i][k]; if(s>=P)s-=P;} N[i]=s;}
  for(int n=1;n<=NMAX;n++){
    // list contents with sum n
    vector<array<int,4>> cs; for(int a=0;a<=n;a++)for(int b=0;a+b<=n;b++)for(int c=0;a+b+c<=n;c++) cs.push_back({a,b,c,n-a-b-c});
    int K=n+1; vector<u64> G2((size_t)K*K*K*K,0); // d each <=n, index d0..d3 (d3 determined but keep)
    int T=omp_get_max_threads(); vector<vector<u64>> loc(T, vector<u64>((size_t)K*K*K,0));
    #pragma omp parallel for schedule(dynamic,16)
    for(size_t i=0;i<cs.size();i++){ auto &c=cs[i]; u64 Nc=N[idx(c[0],c[1],c[2],c[3])]; if(!Nc) continue; auto &lg=loc[omp_get_thread_num()];
      for(int a=0;a<=n-c[0];a++)for(int b=0;a+b<=n && b<=n-c[1];b++)for(int cc=0;a+b+cc<=n && cc<=n-c[2];cc++){int d=n-a-b-cc; if(d>n-c[3]) continue;
        u64 v=mm(Nc,N[idx(a,b,cc,d)]); size_t j=((size_t)(c[0]+a)*K+(c[1]+b))*K+(c[2]+cc); u64 t=lg[j]+v; if(t>=P)t-=P; lg[j]=t;}}
    vector<u64> g((size_t)K*K*K,0); for(int t=0;t<T;t++) for(size_t j=0;j<g.size();j++){u64 s=g[j]+loc[t][j]; if(s>=P)s-=P; g[j]=s;}
    u64 tot=0;
    for(int a=0;a<=n;a++)for(int b=0;b<=n;b++)for(int c=0;c<=n;c++){int d=2*n-a-b-c; if(d<0||d>n) continue;
      u64 x=g[((size_t)a*K+b)*K+c], y=g[((size_t)(n-a)*K+(n-b))*K+(n-c)]; tot=(tot+mm(x,y))%P;}
    printf("%d %llu\n",n,tot); fflush(stdout);
  }
}
