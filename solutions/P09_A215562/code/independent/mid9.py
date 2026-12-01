import json, sympy as sp
from fractions import Fraction as F
from math import comb, factorial
a4=json.load(open('dp_k4_N250.json'))
q,v,z=sp.symbols('q v z')
def Bnl(m,L):  # (9)
    s=sum(comb(4*m+1,i)*sp.binomial(-4*m+2+2*L, L+1-i) * (-1)**(L+1-i) for i in range(L+2))
    return comb(4*m,L)*int(s)
def gbin(x,k):
    r=F(1)
    for i in range(k): r*=(x-i)
    return r/factorial(k)
ok10=all(Bnl(m,L)==2**(2*L+3)*comb(4*m,L)*(gbin(F(4*m+1,2),L+2)-gbin(F(2*m),L+2)) for m in range(1,25) for L in range(0,2*m))
print('(10) B_{n,l} closed form, n<=24, l<2n:',ok10)
def a8(m):  # positive formula (8)
    tot=F(0)
    for s in range(m//3+1):
        for t in range((m-3*s)//2+1):
            r=m-3*s-2*t; N=m-s-t
            pre=F(factorial(N-1),factorial(s)**2*factorial(t)*factorial(r))
            for L in range(N):
                k=N-1-L
                cf=sum(comb(r,i)*2**i*comb(2*m-t-1+k-i,k-i) for i in range(min(r,k)+1))
                tot+=pre*Bnl(m,L)*cf
    return tot
print('(8) positive double/triple sum vs DP n=1..30:', all(a8(m)==a4[m] for m in range(1,31)))
# (14) and (15)
okR=True
for m in range(1,20):
    R=sum(sp.Rational(factorial(m-s-t-1),factorial(s)**2*factorial(t)*factorial(m-3*s-2*t))*v**(s+t)*(1+2*v)**(m-3*s-2*t)*(1-v)**t for s in range(m//3+1) for t in range((m-3*s)//2+1))
    J=lambda k: sum(comb(k,i)**2*v**i for i in range(k+1))
    okR &= sp.expand(R-(3*J(m)+(v-1)*J(m-1))/(2*m))==0
    ser=sp.series(R*(1-v)**(-2*m),v,0,m+2).removeO()
    okR &= all(ser.coeff(v,k)==sp.Rational(m+3*k,(m+k)**2)*comb(m+k,k)**2 for k in range(m+1))
print('(14),(15) for n=1..19:',okR)
