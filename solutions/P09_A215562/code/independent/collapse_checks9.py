"""Exact symbolic checks for the collapse (8) -> (16) of the A215562 paper (Section 5).
(a) factorisation A - b w - g/w = (A+s)/2 (1 - 2b w/(A+s)) (1 - 2g/((A+s) w)), s^2 = A^2 - 4bg;
(b) discriminant factorisation (13);
(c) logarithmic derivative: -z d/dz log((A+s)/2) = N/(2s) - 3/2, N = 3-(1+2v)z+v(1-v)z^2 = (1-vz)(3+(v-1)z);
(d) coefficient formula (15) from (14) and Euler's transformation, for n<=25 (series check)."""
import sympy as sp
from math import comb
v,z,w,s,A,b,g=sp.symbols('v z w s A b g')
# (a)
lhs=A-b*w-g/w
rhs=(A+s)/2*(1-2*b*w/(A+s))*(1-2*g/((A+s)*w))
num=sp.numer(sp.together(lhs-rhs)); num=sp.expand(num).subs(s**2,A**2-4*b*g)
print('(a) CT-log factorisation residual:',sp.simplify(sp.expand(num)))
# (b)
Az=1-(1+2*v)*z-v*(1-v)*z**2; Dl=Az**2-4*v*z**3
print('(b) discriminant factorisation:',sp.expand(Dl-(1-v*z)**2*(1-2*(1+v)*z+(1-v)**2*z**2))==0)
# (c)
Q=(Az+s)/2; dQ=(sp.diff(Az,z)+sp.diff(Dl,z)/(2*s))/2
N=3-(1+2*v)*z+v*(1-v)*z**2
e=sp.expand((-2*z*dQ*s-(N-3*s)*Q)*2*s)
for _ in range(3): e=sp.expand(e.subs(s**3,s*Dl).subs(s**2,Dl))
print('(c) log-derivative residual:',sp.simplify(e), ' N factorisation:',sp.expand(N-(1-v*z)*(3+(v-1)*z))==0)
# (d) J_n Euler transform and (15)
ok=True
for n in range(1,26):
    J=lambda m: sum(comb(m,k)**2*v**k for k in range(m+1))
    ser=sp.series(J(n)*(1-v)**(-2*n-1),v,0,n+3).removeO()
    ok&=all(ser.coeff(v,k)==comb(n+k,k)**2 for k in range(n+3))
    R=(3*J(n)+(v-1)*J(n-1))/(2*n)
    ser=sp.series(R*(1-v)**(-2*n),v,0,n+2).removeO()
    ok&=all(ser.coeff(v,k)==sp.Rational(n+3*k,(n+k)**2)*comb(n+k,k)**2 for k in range(n+2))
print('(d) Euler transformation and (15) for n<=25:',ok)
