import json, sympy as sp
from fractions import Fraction as F
n=sp.symbols('n'); D='../../certificates/'
o=json.load(open(D+'order7_operator.json'))
L=[sp.Poly(sp.sympify(v,locals={'n':n}),n) for v in o['polynomials']]
raw=json.load(open(D+'order7_raw_operator.json'))
Rr=[sp.Poly(sp.sympify(v,locals={'n':n}),n) for v in raw['polynomials']]
M=sp.sympify(raw['normalization_multiplier'],locals={'n':n})
for j in range(8):
    for nv in [0,3,17,101]:
        ratio=F(1)
        for t in range(1,j+1): ratio*=(nv+t)**4
        for t in range(1,4*j+1): ratio/=(4*nv+t)
        Mv=sp.Rational(M.subs(n,nv))
        lhs=F(int(Rr[j].eval(nv))); rhs=F(int(Mv.p),int(Mv.q))*int(L[j].eval(nv))*ratio
        print(j,nv,lhs==rhs, end='; ')
    print()
Mn,Md=sp.fraction(sp.together(M))
ok=True
for j in range(8):
    lhs=Rr[j]*sp.Poly(sp.prod([4*n+t for t in range(1,4*j+1)]),n)*sp.Poly(Md,n)
    rhs=L[j]*sp.Poly(sp.prod([(n+t)**4 for t in range(1,j+1)]),n)*sp.Poly(Mn,n)
    ok &= (lhs==rhs)
print('polynomial identity of conversion:',ok)
