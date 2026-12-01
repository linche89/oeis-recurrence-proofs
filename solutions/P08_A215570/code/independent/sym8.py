import json, sympy as sp, time
from fractions import Fraction as F
from math import factorial
n,j=sp.symbols('n j')
t0=time.time()
d=json.load(open('../../certificates/certificate_polynomials.json'))
W={k:sum(c*j**a*n**b for a,b,c in d[k]) for k in ('W0','Whalf')}
p=[-2*(n+1)*(n+2)*(65*n**3+593*n**2+1772*n+1740),
   2015*n**5+24428*n**4+114387*n**3+258294*n**2+281088*n+118368,
   -4*(910*n**5+11032*n**4+52047*n**3+119686*n**2+134365*n+58980),
   3*(3*n+8)*(3*n+10)*(65*n**3+398*n**2+781*n+496)]
def T(alpha,N,J):  # gamma form
    return (2**(N+1)*(-1)**J*sp.gamma(N+1)*sp.gamma(N+2)**2*sp.gamma(2*N-2*J+1)/(sp.gamma(3*N+2)*sp.gamma(J+1)*sp.gamma(N-J+1)*sp.gamma(N-2*J+1))
            *sp.gamma(2*N+alpha-J+1)/(sp.gamma(N+2)*sp.gamma(N+alpha-J)))
Dn=9*(3*n+2)*(3*n+4)*(3*n+5)*(3*n+7)
Jn=sp.prod([2*j-n-r for r in (1,2,3)])
R={0: -4*j*(j-2*n-1)*(2*j-2*n-1)*W['W0']/(Dn*(j-n)*(j-n-1)*(j-n-2)*Jn),
   sp.Rational(1,2): -4*j*(2*j-4*n-3)*W['Whalf']/(Dn*Jn)}
for al in (0,sp.Rational(1,2)):
    base=T(al,n,j)
    Ar=[sp.simplify(sp.combsimp(T(al,n+k,j)/base)) for k in range(4)]
    Br=sp.simplify(sp.combsimp(T(al,n,j+1)/base))
    lhs=Br*R[al].subs(j,j+1)-R[al]
    rhs=sum(p[k].subs(n,n)*Ar[k] for k in range(4))  # p_k(n) * T(n+k)/T(n)
    num=sp.numer(sp.together(lhs-rhs))
    print('alpha',al,'identity (8) numerator zero:', sp.expand(num)==0, 'B ratio',sp.factor(Br))
print('time',time.time()-t0)
# exact integer-point telescoping check using pole-free forms (10),(11) as written in the doc
def fac(x):
    return None if x<0 else factorial(x)
def rf(x,k):
    r=F(1)
    for i in range(k): r*=(x+i)
    return r
def gbin(x,k):
    r=F(1)
    for i in range(k): r*=(x-i)
    return r/factorial(k)
def Tval(al,N,J):
    if J<0 or N-2*J<0: return F(0)
    pre=F(2**(N+1)*(-1)**J*factorial(N)*factorial(N+1)**2*factorial(2*N-2*J), factorial(3*N+1)*factorial(J)*factorial(N-J)*factorial(N-2*J))
    return pre*gbin(F(2*N-J) if al==0 else F(4*N+1-2*J,2), N+1)
Wf={k:sp.lambdify((n,j),W[k]) for k in W}
def inv(x): return F(0) if x<0 else F(1,factorial(x))
def G(al,N,J):
    Dv=9*(3*N+2)*(3*N+4)*(3*N+5)*(3*N+7)
    if al==0:
        return -F(2**(N+3)*(-1)**J*factorial(N)*factorial(N+1)*factorial(2*N+1-2*J)*factorial(2*N+1-J)*int(Wf['W0'](N,J)), Dv*factorial(3*N+1))*inv(J-1)*inv(N-J)*inv(N-J+2)*inv(N-2*J+3)
    return -F(2**(N+4)*(-1)**J*factorial(N)*factorial(N+1)*factorial(2*N-2*J),Dv*factorial(3*N+1))*rf(F(2*N+1-2*J,2),N+2)*int(Wf['Whalf'](N,J))*inv(J-1)*inv(N-J)*inv(N-2*J+3)
pf=[sp.lambdify(n,q) for q in p]
ok=True
for al in (0,'h'):
    for N in range(4,61):
        M=(N+3)//2
        for J in range(0,M+1):
            lhs=sum(int(pf[k](N))*Tval(0 if al==0 else 1,N+k,J) for k in range(4))
            if lhs!=G(0 if al==0 else 1,N,J+1)-G(0 if al==0 else 1,N,J): ok=False; print('fail',al,N,J)
        if G(0 if al==0 else 1,N,0)!=0 or G(0 if al==0 else 1,N,M+1)!=0: ok=False; print('bdry fail',al,N)
print('pointwise telescoping (9) with forms (10),(11), n=4..60, all j in 0..M:', ok)
# check G(10)/(R*T) == 1 at non-integer n (meromorphic identity)
import mpmath as mp
mp.mp.dps=40
for al in (0,sp.Rational(1,2)):
    for (nv,jv) in [(7.3,2),(10.61,3),(5.17,1)]:
        Rv=complex(R[al].subs({n:nv,j:jv}))
        Tv=complex(T(al,sp.Float(nv,40),jv).evalf(40))
        if al==0:
            Gv=-(2**(nv+3)*(-1)**jv*mp.gamma(nv+1)*mp.gamma(nv+2)*mp.gamma(2*nv+2-2*jv)*mp.gamma(2*nv+2-jv)*W['W0'].subs({n:nv,j:jv}))/((9*(3*nv+2)*(3*nv+4)*(3*nv+5)*(3*nv+7))*mp.gamma(3*nv+2)*mp.gamma(jv)*mp.gamma(nv-jv+1)*mp.gamma(nv-jv+3)*mp.gamma(nv-2*jv+4))
        else:
            Gv=-(2**(nv+4)*(-1)**jv*mp.gamma(nv+1)*mp.gamma(nv+2)*mp.gamma(2*nv-2*jv+1)*mp.rf(nv+0.5-jv,nv+2)*W['Whalf'].subs({n:nv,j:jv}))/((9*(3*nv+2)*(3*nv+4)*(3*nv+5)*(3*nv+7))*mp.gamma(3*nv+2)*mp.gamma(jv)*mp.gamma(nv-jv+1)*mp.gamma(nv-2*jv+4))
        print('alpha',al,'n=',nv,'G/(R T)=',complex(Gv)/(Rv*Tv))
