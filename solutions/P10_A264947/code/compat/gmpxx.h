// Minimal stand-in for GMP's C++ header <gmpxx.h>, for toolchains that ship
// libgmp but not libgmpxx (e.g. Strawberry Perl's MinGW g++ on Windows).
// It implements only the mpz_class operations used by the package's two C++
// checkers (verify_common_factor.cpp, integer_poly_fast.cpp). All arithmetic
// is delegated to the C library libgmp, so exactness is unchanged.
#ifndef P10_COMPAT_GMPXX_H
#define P10_COMPAT_GMPXX_H
#include <gmp.h>
#include <istream>
#include <ostream>
#include <string>
#include <stdexcept>
class mpz_class {
  mpz_t v;
public:
  mpz_class(){mpz_init(v);}
  mpz_class(long x){mpz_init_set_si(v,x);}
  mpz_class(int x){mpz_init_set_si(v,x);}
  mpz_class(unsigned long x){mpz_init_set_ui(v,x);}
  explicit mpz_class(const std::string&s){mpz_init(v);if(mpz_set_str(v,s.c_str(),10))throw std::invalid_argument("mpz_class: bad integer");}
  mpz_class(const mpz_class&o){mpz_init_set(v,o.v);}
  mpz_class(mpz_class&&o) noexcept {mpz_init(v);mpz_swap(v,o.v);}
  ~mpz_class(){mpz_clear(v);}
  mpz_class& operator=(const mpz_class&o){if(this!=&o)mpz_set(v,o.v);return *this;}
  mpz_class& operator=(mpz_class&&o) noexcept {mpz_swap(v,o.v);return *this;}
  mpz_class& operator=(long x){mpz_set_si(v,x);return *this;}
  mpz_ptr get_mpz_t(){return v;}
  mpz_srcptr get_mpz_t() const {return v;}
  mpz_class& operator+=(const mpz_class&o){mpz_add(v,v,o.v);return *this;}
  mpz_class& operator-=(const mpz_class&o){mpz_sub(v,v,o.v);return *this;}
  mpz_class& operator*=(const mpz_class&o){mpz_mul(v,v,o.v);return *this;}
  friend mpz_class operator+(mpz_class a,const mpz_class&b){a+=b;return a;}
  friend mpz_class operator-(mpz_class a,const mpz_class&b){a-=b;return a;}
  friend mpz_class operator*(mpz_class a,const mpz_class&b){a*=b;return a;}
  friend mpz_class operator*(unsigned long s,const mpz_class&b){mpz_class r;mpz_mul_ui(r.v,b.v,s);return r;}
  friend mpz_class operator*(const mpz_class&b,unsigned long s){return s*b;}
  friend bool operator==(const mpz_class&a,long x){return mpz_cmp_si(a.v,x)==0;}
  friend bool operator!=(const mpz_class&a,long x){return mpz_cmp_si(a.v,x)!=0;}
  friend bool operator==(const mpz_class&a,int x){return mpz_cmp_si(a.v,x)==0;}
  friend bool operator!=(const mpz_class&a,int x){return mpz_cmp_si(a.v,x)!=0;}
  friend bool operator==(const mpz_class&a,const mpz_class&b){return mpz_cmp(a.v,b.v)==0;}
  friend bool operator!=(const mpz_class&a,const mpz_class&b){return mpz_cmp(a.v,b.v)!=0;}
  friend std::istream& operator>>(std::istream&in,mpz_class&a){std::string s;if(in>>s){if(mpz_set_str(a.v,s.c_str(),10))in.setstate(std::ios::failbit);}return in;}
  friend std::ostream& operator<<(std::ostream&out,const mpz_class&a){char*s=mpz_get_str(nullptr,10,a.v);out<<s;void(*fr)(void*,size_t);mp_get_memory_functions(nullptr,nullptr,&fr);fr(s,std::char_traits<char>::length(s)+1);return out;}
};
#endif
