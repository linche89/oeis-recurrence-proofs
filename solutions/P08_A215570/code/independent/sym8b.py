import json, sympy as sp
exec(open('sym8.py').read().split("for al in (0,sp.Rational(1,2)):\n    base")[0])
A_=sp.symbols('A_')
for alv in (0,sp.Rational(1,2)):
    base=T(A_,n,j)
    Ar=[sp.factor(sp.combsimp(T(A_,n+k,j)/base)).subs(A_,alv) for k in range(4)]
    Br=sp.factor(sp.combsimp(T(A_,n,j+1)/base)).subs(A_,alv)
    print(alv, 'A ratio', sp.factor(Ar[1]), ' B ratio', sp.factor(Br))
    lhs=Br*R[alv].subs(j,j+1)-R[alv]
    rhs=sum(p[k]*Ar[k] for k in range(4))
    print('alpha',alv,'identity (8) zero:', sp.expand(sp.numer(sp.together(lhs-rhs)))==0)
