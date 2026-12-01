import json, sympy as sp, time
from fractions import Fraction as F
from math import comb, factorial
n,l=sp.symbols('n l'); D='../../certificates/'
def gbin(x,k):
    r=F(1)
    for i in range(k): r*=(x-i)
    return r/factorial(k)
def Uv(al,m,L):  # integer point value, al in {0, 1/2} as Fraction
    if L<0 or m-1-L<0: return F(0)
    return F(factorial(m)**4,factorial(4*m))*2**(2*L+3)*comb(4*m,L)*F(4*m-3-3*L,(2*m-1-L)**2)*comb(2*m-1-L,m-1-L)**2*gbin(2*m+al,L+2)
def s(al,m):
    if m==0: return F(1) if al else F(0)
    return sum(Uv(al,m,L) for L in range(m))
NMAX=150
S={al:[s(al,m) for m in range(NMAX+8)] for al in (F(0),F(1,2))}
for label,al in (('zero',F(0)),('half',F(1,2))):
    d=json.load(open(D+f'certificate_{label}.json')); r=d['order']
    P=[sp.lambdify(n,sp.sympify(v,locals={'n':n})) for v in json.load(open(D+f'exact_{label}_operator.json'))['polynomials']]
    ok=all(sum(int(P[j](m))*S[al][m+j] for j in range(r+1))==0 for m in range(NMAX))
    print(label,'component recurrence (18) exact for n=0..',NMAX-1,':',ok)
    # pointwise telescoping
    Xp=sp.lambdify((n,l),sum(sp.sympify(c,locals={'n':n})*l**k for k,c in enumerate(d['X_coefficients'])))
    Bp=sp.sympify(d['B'],locals={'n':n,'l':l}); Dp=sp.sympify(d['H_denominator'],locals={'n':n,'l':l})
    Xs=sum(sp.sympify(c,locals={'n':n})*l**k for k,c in enumerate(d['X_coefficients']))
    Rf=sp.lambdify((n,l),sp.together(Bp*Xs/Dp))
    ok=True
    for m in range(r+2,40):
        def G(L):
            V=Uv(al,m+r,L)/(4*(m+r)-3-3*L)
            if V==0: return F(0)
            rr=sp.Rational(sp.together(Bp*Xs/Dp).subs({n:m,l:L}))
            return V*F(int(rr.p),int(rr.q))
        Gs=[G(L) for L in range(m+r+1)]
        if Gs[0]!=0 or Gs[m+r]!=0: ok=False
        for L in range(m+r):
            if Gs[L+1]-Gs[L]!=sum(int(P[j](m))*Uv(al,m+j,L) for j in range(r+1)): ok=False; print('fail',m,L)
    print(label,'pointwise telescoping incl. endpoints n=r+2..39:',ok)
json.dump({'zero':[str(x) for x in S[F(0)]],'half':[str(x) for x in S[F(1,2)]]},open('s9.json','w'))
