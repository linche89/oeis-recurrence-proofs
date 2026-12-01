"""Standalone exact checker for the A215562 order-seven proof.

No guessing or floating-point arithmetic is used. The operator/certificate
JSON files form the complete finite symbolic certificate.
"""
from pathlib import Path
from collections import Counter
from math import factorial
from fractions import Fraction
import json
import sympy as s
from single_sum import components,single_sum
from positive_formula import direct

D=Path(__file__).resolve().parent.parent.parent/'certificates'
n,l=s.symbols('n l');K=s.QQ.frac_field(n)
def lp(v):return s.Poly(v,l,domain=K)
def np(v):return s.Poly(v,n,domain=s.QQ)
def parse(v):return s.sympify(v,locals={'n':n,'l':l})
def read(name):return json.loads((D/name).read_text())

def check_kernel_algebra():
    A,B,C,D0,u,x,y=s.symbols('A B C D u x y')
    G=(-A**3*C**3*u+A**2*B*C**2*D0+3*A**2*C**2*u**2-A**2*D0**3
       +A*B*C*D0*u-3*A*C*u**3-B**3*C**2+B**2*D0**2-2*B*D0*u**2+u**4)
    p=s.Poly(s.expand(G.subs(u,x*y)),x,y)
    while any(i>=2 or j>=2 for (i,j),c in p.terms()):
        expr=0
        for (i,j),c in p.terms():
            if i>=2:expr+=c*x**(i-2)*y**j*(A*y+B)
            elif j>=2:expr+=c*x**i*y**(j-2)*(C*x+D0)
            else:expr+=c*x**i*y**j
        p=s.Poly(s.expand(expr),x,y)
    assert p.is_zero
    a,b,c,e,q=s.symbols('a b c e q')
    xx=a*c*e**2;h=q*a**3*e**2/b+b*c**3*e**4
    kernel=((1+q-e)*(1+q**3-q*e)**3
      +(1+q)**2*xx*(1+q**3-q*e)*(q**3-3*q**2-3*q+1+2*q*e)
      +(1+q)**4*(q*xx**2+(1-q)**2*h))
    sub={A:(q-1)/q,B:-a/b,C:q*(1-q)/(b*e),D0:-q*c/b,
         u:q*(q+1-e)/(b*e*(q+1))}
    assert s.cancel(G.subs(sub)-q*kernel/(b**4*e**4*(1+q)**4))==0
    xx,h,v,AA,BB=s.symbols('xx h v AA BB')
    kernel=((1+q-e)*(1+q**3-q*e)**3
      +(1+q)**2*xx*(1+q**3-q*e)*(q**3-3*q**2-3*q+1+2*q*e)
      +(1+q)**4*(q*xx**2+(1-q)**2*h))
    transformed=kernel.subs({e:(1+q)*(1+(1-q)**2*v/q),
                            xx:AA*(1-q)**4/q,h:BB*(1-q)**6/q})
    expected=(1-q)**8*(1+q)**4/q*(AA*(1+v-2*v*v)+AA*AA+BB-v*(1-v)**3)
    assert s.cancel(transformed-expected)==0
    z=s.symbols('z')
    a0=1-(1+2*v)*z-v*(1-v)*z*z
    assert s.expand(a0*a0-4*v*z**3-(1-v*z)**2*(1-2*(1+v)*z+(1-v)**2*z*z))==0
    assert s.expand(3-(1+2*v)*z+v*(1-v)*z*z-(1-v*z)*(3+(v-1)*z))==0
    print('PASS weighted-kernel elimination, implicit substitution, Legendre factorization.')

def ratio_to_largest(j,r,a):
    roots=Counter();scalar=s.Integer(1)
    for t in range(j,r):
        m=n+t
        for root,power in [(m,2),(2*m+a-1,1),(2*m+a,1)]+[(4*m+k,1) for k in range(1,5)]:
            roots[s.expand(root)]+=power
        for root in [2*m-1,2*m]:roots[s.expand(root)]-=2
        scalar/=((m+1)**2*(2*m+a+1)*(2*m+a+2))
    top=lp(4*(n+j)-3-3*l);bottom=lp(1)
    for root,power in roots.items():
        if power>0:top*=lp(l-root)**power
        if power<0:bottom*=lp(l-root)**(-power)
    return top.mul_ground(s.cancel(scalar)),bottom

def component_value(label,k):
    if k==0:return s.Integer(label=='half')
    value=components(k)[int(label=='half')]
    return s.Rational(value.numerator,value.denominator)*s.factorial(k)**4/s.factorial(4*k)

def check_component(label):
    d=read(f'certificate_{label}.json');r=d['order'];a=s.Rational(d['alpha'])
    P=[parse(v) for v in d['operator']]
    assert P==[parse(v) for v in read(f'exact_{label}_operator.json')['polynomials']]
    N,den,A,B,C0=[lp(parse(d[key])) for key in ['H_numerator','H_denominator','A','B','C0']]
    assert C0==lp(1)
    X=sum((lp(l**k).mul_ground(parse(c)) for k,c in enumerate(d['X_coefficients'])),lp(0))
    reconstructed=lp(0)
    for j,p in enumerate(P):
        top,bottom=ratio_to_largest(j,r,a)
        reconstructed+=(top*den.exquo(bottom)).mul_ground(p)
    assert reconstructed==N
    m=n+r
    rnum=lp(4*(4*m-l)*(m-1-l)**2*(2*m+a-2-l))
    rden=lp((l+1)*(l+3)*(2*m-2-l)**2)
    assert rnum*den*B.shift(1)==rden*den.shift(1)*A
    assert A*X.shift(1)-B*X==N
    # The general finite telescoping proof is regular for n>=r+2.
    # Every remaining nonnegative n is an exact finite boundary check.
    for k in range(r+2):
        assert sum(p.subs(n,k)*component_value(label,k+j) for j,p in enumerate(P))==0
    assert all(c>0 for c in np(P[-1]).all_coeffs())
    print(f'PASS {label}: exact Gosper certificate and all exceptional indices n=0..{r+1}.')
    return [np(p) for p in P]

def check_common_multiple(P,Q):
    d=read('order7_operator.json')
    L=[np(parse(v)) for v in d['polynomials']]
    A=[np(parse(v)) for v in d['left_multipliers_zero']]
    B=[np(parse(v)) for v in d['left_multipliers_half']]
    G=np(parse(d['common_divisor']))
    for k in range(8):
        left=sum((A[i]*P[k-i].shift(i) for i in range(5) if 0<=k-i<=3),np(0))
        right=sum((B[i]*Q[k-i].shift(i) for i in range(4) if 0<=k-i<=4),np(0))
        assert left==right==G*L[k]
    assert all(c>0 for c in G.all_coeffs())
    assert all(c>0 for c in L[-1].all_coeffs())
    assert [p.degree() for p in L]==[57]*8
    print('PASS exact Ore common multiple: order7 degree57; common divisor and leading coefficient positive for n>=0.')
    raw=read('order7_raw_operator.json')
    R=[np(parse(v)) for v in raw['polynomials']]
    multiplier=K.from_sympy(parse(raw['normalization_multiplier']))
    for j,(p,q) in enumerate(zip(L,R)):
        ratio=s.prod((n+t)**4 for t in range(1,j+1))/s.prod(4*n+t for t in range(1,4*j+1))
        assert K.from_sympy(q.as_expr())==multiplier*K.from_sympy(p.as_expr())*K.from_sympy(ratio)
    assert all(c>0 for c in R[-1].all_coeffs())
    assert [p.degree() for p in R]==[63]*8
    print('PASS original A215562 operator: order7 degree63, leading coefficient positive for every n>=0.')
    values=[single_sum(k) for k in range(11)]
    assert values==[direct(k) for k in range(11)]
    for k in range(4):
        assert sum(p.eval(k)*values[k+j] for j,p in enumerate(R))==0
    print('PASS original prefix-walk definition versus exact one-sum formula and scalar recurrence.')
    print('Initial values a(0)..a(6):',values[:7])

if __name__=='__main__':
    check_kernel_algebra()
    P=check_component('zero');Q=check_component('half')
    check_common_multiple(P,Q)
    print('ALL EXACT CHECKS PASSED. This is an all-index proof, not a finite-term guess.')
