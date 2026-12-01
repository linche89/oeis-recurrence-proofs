import json, sys, sympy as sp
from fractions import Fraction as F
from math import comb, factorial
n=sp.symbols('n')
def gbin(x,k):  # generalized binomial, x Fraction, k int
    if k<0: return F(0)
    r=F(1)
    for i in range(k): r*= (x-i)
    return r/factorial(k)
# ---- #8: KK23 / OEIS recurrence (typed from problem statement)
c3=3*(n+1)*(n+2)**3*(n+4)**2*(3*n+8)*(3*n+10)*(65*n**3+398*n**2+781*n+496)*(n+3)**4
c2=-20*(n+1)*(n+2)**3*(5*n+11)*(5*n+12)*(5*n+13)*(5*n+14)*(910*n**5+11032*n**4+52047*n**3+119686*n**2+134365*n+58980)*(n+3)**2
c1=25*(n+1)*(n+2)*(5*n+6)*(5*n+7)*(5*n+8)*(5*n+9)*(5*n+11)*(5*n+12)*(5*n+13)*(5*n+14)*(2015*n**5+24428*n**4+114387*n**3+258294*n**2+281088*n+118368)
c0=-250*(5*n+1)*(5*n+2)*(5*n+3)*(5*n+4)*(5*n+6)*(5*n+7)*(5*n+8)*(5*n+9)*(5*n+11)*(5*n+12)*(5*n+13)*(5*n+14)*(65*n**3+593*n**2+1772*n+1740)
C8=[sp.lambdify(n,sp.expand(c)) for c in (c0,c1,c2,c3)]
print('deg', [sp.degree(sp.expand(c),n) for c in (c0,c1,c2,c3)])
a5=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'dp_k5_N80.json'))
bad=[m for m in range(len(a5)-3) if sum(C8[k](m)*a5[m+k] for k in range(4))!=0]
print('#8 recurrence checked n=0..',len(a5)-4,'failures',bad)
# #8 formula (5): b(n) = (4n)!/(n!(3n+1)!) [x^n] (1+x)^{3n+1}(1-x)^{-2n} sum C(n,j)^2 x^j, a=C(5n,n) b
def a8(m):
    tot=0
    for j in range(m+1):
        # [x^{m-j}] (1+x)^{3m+1}(1-x)^{-2m}
        r=m-j
        tot+=comb(m,j)**2*sum(comb(3*m+1,i)*comb(2*m-1+r-i,r-i) if m>0 else comb(3*m+1,i)*(1 if r==i else 0) for i in range(r+1))
    b=F(factorial(4*m)*tot, factorial(m)*factorial(3*m+1))
    return comb(5*m,m)*b
# formula (7): u_n = sum_j T_{1/2}-T_0
def a8_7(m):
    u=F(0)
    for j in range(m//2+1):
        pre=F(2**(m+1)*(-1)**j*factorial(m)*factorial(m+1)**2*factorial(2*m-2*j), factorial(3*m+1)*factorial(j)*factorial(m-j)*factorial(m-2*j))
        u+=pre*(gbin(F(4*m+1-2*j,2),m+1)-gbin(F(2*m-j),m+1))
    return u*factorial(5*m)/(factorial(m)**3*factorial(m+1)**2)
print('#8 formula (5) all n:', all(a8(m)==a5[m] for m in range(len(a5))), ' formula (7):', all(a8_7(m)==a5[m] for m in range(len(a5))))
