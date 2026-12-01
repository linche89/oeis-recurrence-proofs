"""Derived Lagrange coefficient formula for A215562, not a guessed recurrence."""
from math import comb, factorial
from fractions import Fraction
from functools import lru_cache

def coefficient_formula(n, modulus=None):
    if n==0:return 1
    B=[]
    for ell in range(n):
        exponent=4*n-2-2*ell
        value=sum(comb(4*n+1,k)*comb(exponent+ell-k,ell+1-k)
                  for k in range(ell+2))
        value*=comb(4*n,ell)
        B.append(value if modulus is None else value%modulus)
    ans=Fraction(0) if modulus is None else 0
    for s in range(n//3+1):
        for t in range((n-3*s)//2+1):
            r=n-3*s-2*t
            N=n-s-t
            power=2*n-t
            coeff=[sum(comb(r,j)*2**j*comb(power+k-j-1,k-j)
                       for j in range(min(r,k)+1))
                   for k in range(N)]
            v=sum(B[ell]*coeff[N-1-ell] for ell in range(N))
            if modulus is None:
                ans+=Fraction(factorial(N-1)*v,
                              factorial(s)**2*factorial(t)*factorial(r))
            else:
                den=factorial(s)**2*factorial(t)*factorial(r)
                ans=(ans+factorial(N-1)*v*pow(den%modulus,-1,modulus))%modulus
    if modulus is None:
        assert ans.denominator==1
        return ans.numerator
    return ans

def direct(n):
    @lru_cache(None)
    def go(a,b,c,d):
        h=a+3*b-c-3*d
        if h<0:return 0
        if a==b==c==d==n:return 1
        return ((go(a+1,b,c,d) if a<n else 0)+
                (go(a,b+1,c,d) if b<n else 0)+
                (go(a,b,c+1,d) if c<n else 0)+
                (go(a,b,c,d+1) if d<n else 0))
    return go(0,0,0,0)

if __name__=="__main__":
    values=[]
    for n in range(11):
        a=coefficient_formula(n)
        assert a==direct(n),(n,a,direct(n))
        values.append(a)
    print(values)
    print("PASS: positive finite formula versus original balanced prefix walks n=0..10.")
