#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
#include <algorithm>

// Exact independent integer determinant checker for a recurrence evaluation
// minor. No floating point or recurrence guess is used.
template<uint32_t P> uint32_t power(uint32_t a,uint32_t k){
  uint64_t v=1;
  while(k){if(k&1)v=v*a%P;a=uint64_t(a)*a%P;k>>=1;}
  return uint32_t(v);
}
template<uint32_t P> int run(const char* path,int r,int d,int start){
  std::ifstream in(path);int n;uint64_t x;std::vector<uint32_t> a;
  while(in>>n>>x){if(n>=int(a.size()))a.resize(n+1);a[n]=x%P;}
  int N=(r+1)*(d+1);
  if(start+N-1+r>=int(a.size())){std::cerr<<"insufficient terms\n";return 2;}
  std::vector<uint32_t> M(size_t(N)*N);
  for(int i=0;i<N;++i){
    uint32_t v=1;
    for(int k=0;k<=d;++k){
      for(int j=0;j<=r;++j)M[size_t(i)*N+j*(d+1)+k]=uint64_t(a[start+i+j])*v%P;
      v=uint64_t(v)*(start+i)%P;
    }
  }
  uint32_t det=1;
  for(int j=0;j<N;++j){
    int row=j;while(row<N&&M[size_t(row)*N+j]==0)++row;
    if(row==N){std::cout<<"singular column "<<j<<'\n';return 1;}
    if(row!=j){for(int k=j;k<N;++k)std::swap(M[size_t(j)*N+k],M[size_t(row)*N+k]);det=P-det;}
    uint32_t pivot=M[size_t(j)*N+j];det=uint64_t(det)*pivot%P;
    uint32_t inv=power<P>(pivot,P-2);
    for(int k=j;k<N;++k)M[size_t(j)*N+k]=uint64_t(M[size_t(j)*N+k])*inv%P;
    for(int i=j+1;i<N;++i){
      uint32_t c=M[size_t(i)*N+j];if(!c)continue;
      for(int k=j+1;k<N;++k){
        int64_t z=int64_t(M[size_t(i)*N+k])-uint64_t(c)*M[size_t(j)*N+k]%P;
        if(z<0)z+=P;M[size_t(i)*N+k]=uint32_t(z);
      }
      M[size_t(i)*N+j]=0;
    }
  }
  std::cout<<"prime "<<P<<" order "<<r<<" degree "<<d<<" start "<<start
           <<" size "<<N<<" determinant "<<det<<'\n';return 0;
}
int main(int argc,char**argv){
  if(argc<6){std::cerr<<"rank_minor terms prime order degree start\n";return 2;}
  uint32_t p=std::strtoul(argv[2],nullptr,10);int r=std::atoi(argv[3]),d=std::atoi(argv[4]),start=std::atoi(argv[5]);
  if(p==65521)return run<65521>(argv[1],r,d,start);
  if(p==1000000007)return run<1000000007>(argv[1],r,d,start);
  std::cerr<<"unsupported prime\n";return 2;
}
