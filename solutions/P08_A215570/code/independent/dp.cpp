// count words with n copies of each of 1..k, prefix sums <= j*(k+1)/2, all n<=N simultaneously, mod primes
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using namespace std;
typedef uint64_t u64;
int main(int argc,char**argv){
  int k=atoi(argv[1]); int N=atoi(argv[2]); int np=argc-3;
  vector<u64> P(np); for(int i=0;i<np;i++) P[i]=strtoull(argv[3+i],0,10);
  int D=N+1; long long L=1; for(int i=1;i<k;i++) L*=D; // layer size over c2..ck
  vector<vector<u64>> res(np, vector<u64>(D,0));
  #pragma omp parallel for schedule(dynamic,1)
  for(int pi=0;pi<np;pi++){
    u64 p=P[pi];
    vector<u64> prev(L,0), cur(L,0);
    vector<long long> stride(k,1); // stride for c2..ck : index = sum c_v * stride[v-2]
    for(int v=k-1; v>=1; v--) {}
    // index: c2 most significant ... ck least significant
    vector<long long> st(k+1,0); { long long s=1; for(int v=k; v>=2; v--){ st[v]=s; s*=D; } }
    vector<int> c(k+1,0);
    for(int c1=0;c1<=N;c1++){
      // iterate all c2..ck lexicographically
      for(int v=2;v<=k;v++) c[v]=0;
      for(long long idx=0; idx<L; idx++){
        // decode via incremental counter: c maintained
        long long S=c1, Ln=c1; for(int v=2;v<=k;v++){ S+= (long long)v*c[v]; Ln+=c[v]; }
        u64 val=0;
        if(Ln==0) val=1;
        else if(2*S <= (long long)(k+1)*Ln){
          if(c1>0){ val+=prev[idx]; if(val>=p) val-=p; }
          for(int v=2;v<=k;v++) if(c[v]>0){ val+=cur[idx-st[v]]; if(val>=p) val-=p; }
        }
        cur[idx]=val;
        // increment counter (ck least significant)
        for(int v=k; v>=2; v--){ if(++c[v]<D) break; c[v]=0; }
      }
      // a(c1) = cur at (c1,...,c1)
      long long id=0; for(int v=2;v<=k;v++) id+= (long long)c1*st[v];
      res[pi][c1]=cur[id];
      swap(prev,cur);
    }
  }
  for(int n=0;n<=N;n++){ printf("%d",n); for(int pi=0;pi<np;pi++) printf(" %llu",(unsigned long long)res[pi][n]); printf("\n"); }
}
