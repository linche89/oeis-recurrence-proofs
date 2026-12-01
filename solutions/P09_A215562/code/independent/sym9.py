import json, sympy as sp, time, sys
n,l,A_=sp.symbols('n l A_')
D='../../certificates/'
def U(al,m,L):
    g=sp.gamma
    return (g(m+1)**4/g(4*m+1)*2**(2*L+3)*g(4*m+1)/(g(L+1)*g(4*m-L+1))*(4*m-3-3*L)/(2*m-1-L)**2
            *(g(2*m-L)/(g(m-L)*g(m+1)))**2*g(2*m+A_+1)/(g(L+3)*g(2*m+A_-L-1)))
for label,alv in (('zero',0),('half',sp.Rational(1,2))):
    t0=time.time()
    d=json.load(open(D+f'certificate_{label}.json')); r=d['order']
    P=[sp.sympify(v,locals={'n':n}) for v in json.load(open(D+f'exact_{label}_operator.json'))['polynomials']]
    X=sum(sp.sympify(c,locals={'n':n})*l**k for k,c in enumerate(d['X_coefficients']))
    Bp=sp.sympify(d['B'],locals={'n':n,'l':l}); Dp=sp.sympify(d['H_denominator'],locals={'n':n,'l':l})
    print(label,'B=',sp.factor(Bp),' D=',sp.factor(Dp))
    V=U(A_,n+r,l)/(4*(n+r)-3-3*l)
    c=[sp.factor(sp.combsimp(U(A_,n+j,l)/V)).subs(A_,alv) for j in range(r+1)]
    rho=sp.factor(sp.combsimp(V.subs(l,l+1)/V)).subs(A_,alv)
    print(' rho =',rho)
    lhs=rho*(Bp*X/Dp).subs(l,l+1)-Bp*X/Dp
    rhs=sum(P[j]*c[j] for j in range(r+1))
    num,den=sp.fraction(sp.together(lhs-rhs))
    z=sp.Poly(sp.expand(num),n,l).is_zero
    print(label,'telescoping (23) as identity in Q(n,l):',z,' time %.1f'%(time.time()-t0)); sys.stdout.flush()
