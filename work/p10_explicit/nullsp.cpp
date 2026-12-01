// Modular echelon + nullspace (p < 2^27) of a dense uint32 matrix (rows x cols, row-major binary).
// usage: nullsp in.bin rows cols p out.bin [maxnull]  -> prints "rank R nullity N"; writes up to maxnull basis vectors
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <omp.h>
typedef uint32_t u32; typedef uint64_t u64;
static u64 P;
static u64 pw(u64 a, u64 e){ u64 r=1; a%=P; while(e){ if(e&1) r=r*a%P; a=a*a%P; e>>=1;} return r; }
int main(int argc, char** argv){
  long R=atol(argv[2]), C=atol(argv[3]); P=strtoull(argv[4],0,10); long maxnull = argc>6? atol(argv[6]) : 4;
  std::vector<u32> A((size_t)R*C);
  FILE* f=fopen(argv[1],"rb"); size_t got=fread(A.data(),4,(size_t)R*C,f); fclose(f);
  if(got!=(size_t)R*C){ fprintf(stderr,"short read\n"); return 1; }
  std::vector<long> pivcol; long r=0;
  for(long c=0;c<C && r<R;c++){
    long pr=-1; for(long i=r;i<R;i++) if(A[(size_t)i*C+c]){ pr=i; break; }
    if(pr<0) continue;
    if(pr!=r) for(long j=c;j<C;j++){ u32 t=A[(size_t)r*C+j]; A[(size_t)r*C+j]=A[(size_t)pr*C+j]; A[(size_t)pr*C+j]=t; }
    u32* rowr=&A[(size_t)r*C];
    u64 inv=pw(rowr[c],P-2);
    for(long j=c;j<C;j++) rowr[j]=(u32)(rowr[j]*inv%P);
    #pragma omp parallel for schedule(dynamic,64)
    for(long i=r+1;i<R;i++){
      u32* ri=&A[(size_t)i*C]; u64 fct=ri[c]; if(!fct) continue;
      u64 m=P-fct;
      for(long j=c;j<C;j++) ri[j]=(u32)((ri[j]+m*rowr[j])%P);
    }
    pivcol.push_back(c); r++;
    if(r%2000==0){ fprintf(stderr,"  rank so far %ld at col %ld\n",r,c); fflush(stderr); }
  }
  printf("rank %ld nullity %ld\n", r, C-r); fflush(stdout);
  std::vector<long> pivrow(C,-1); for(long k=0;k<r;k++) pivrow[pivcol[k]]=k;
  FILE* g=fopen(argv[5],"wb"); long written=0;
  for(long fc=C-1;fc>=0 && written<maxnull;fc--){ if(pivrow[fc]>=0) continue;
    std::vector<u64> v(C,0); v[fc]=1;
    for(long k=r-1;k>=0;k--){ long pc=pivcol[k]; const u32* row=&A[(size_t)k*C]; u64 s=0;
      for(long j=pc+1;j<C;j++) if(v[j]) s=(s+(u64)row[j]*v[j])%P;
      v[pc]=(P-s)%P; }
    std::vector<u32> w(C); for(long j=0;j<C;j++) w[j]=(u32)v[j];
    fwrite(w.data(),4,C,g); written++;
  }
  fclose(g);
  return 0;
}
