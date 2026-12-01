#include <gmpxx.h>
#include <sstream>
#include <vector>
#include <string>
#include <cstring>
#include <cstdlib>
#include <stdexcept>

// Exact signed Kronecker substitution. Each output coefficient has absolute
// value < min(lenA,lenB)*maxabsA*maxabsB < 2^(blockbits-1).
// Balanced base-2^blockbits decoding is therefore unique.
extern "C" char* integer_poly_multiply(const char* input_a,const char* input_b) {
 try {
  auto parse=[](const char* input) {
   std::istringstream in(input);std::vector<mpz_class> out;std::string word;
   while(in>>word)out.emplace_back(word);
   return out;
  };
  auto a=parse(input_a),b=parse(input_b);
  if(a.empty()||b.empty())return strdup("");
  size_t abits=0,bbits=0;
  for(auto&v:a)if(v!=0)abits=std::max(abits,mpz_sizeinbase(v.get_mpz_t(),2));
  for(auto&v:b)if(v!=0)bbits=std::max(bbits,mpz_sizeinbase(v.get_mpz_t(),2));
  size_t lg=0;for(size_t z=1;z<std::min(a.size(),b.size());z<<=1)lg++;
  size_t block=abits+bbits+lg+2;
  auto pack=[&](const std::vector<mpz_class>&v) {
   mpz_class z=0;
   for(auto it=v.rbegin();it!=v.rend();++it){mpz_mul_2exp(z.get_mpz_t(),z.get_mpz_t(),block);z+=*it;}
   return z;
  };
  mpz_class c=pack(a)*pack(b),base=1,digit;
  mpz_mul_2exp(base.get_mpz_t(),base.get_mpz_t(),block);
  std::ostringstream out;
  for(size_t i=0;i<a.size()+b.size()-1;i++) {
   mpz_fdiv_r_2exp(digit.get_mpz_t(),c.get_mpz_t(),block);
   if(mpz_tstbit(digit.get_mpz_t(),block-1))digit-=base;
   c-=digit;mpz_tdiv_q_2exp(c.get_mpz_t(),c.get_mpz_t(),block);
   if(i)out<<' ';out<<digit;
  }
  if(c!=0)throw std::runtime_error("balanced Kronecker overflow");
  return strdup(out.str().c_str());
 }catch(...){return nullptr;}
}
extern "C" void integer_poly_free(void* p){free(p);}
