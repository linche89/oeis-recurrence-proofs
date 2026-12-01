import json, sys, sympy as sp
from fractions import Fraction as F
from math import comb, factorial
n=sp.symbols('n')
def gbin(x,k):  # generalized binomial, x Fraction, k int
    if k<0: return F(0)
    r=F(1)
    for i in range(k): r*= (x-i)
    return r/factorial(k)
# ---- #9
a4=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'dp_k4_N250.json'))
R=[sp.lambdify(n,sp.sympify(p,locals={'n':n})) for p in json.load(open('../../certificates/order7_raw_operator.json'))['polynomials']]
bad=[m for m in range(len(a4)-7) if sum(R[k](m)*a4[m+k] for k in range(8))!=0]
print('#9 order-7 raw recurrence checked n=0..',len(a4)-8,'failures',bad)
def a9(m):
    if m==0: return F(1)
    s=F(0)
    for l in range(m):
        s+=2**(2*l+3)*comb(4*m,l)*F(4*m-3-3*l,(2*m-1-l)**2)*comb(2*m-1-l,m-1-l)**2*(gbin(F(4*m+1,2),l+2)-gbin(F(2*m),l+2))
    return s
bad=[m for m in range(len(a4)) if a9(m)!=a4[m]]
print('#9 single sum checked n=0..',len(a4)-1,'failures',bad)
