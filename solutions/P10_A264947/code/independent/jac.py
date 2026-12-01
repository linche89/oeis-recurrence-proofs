import sympy as s, random, mpmath as mp
X,y,t,r,v=s.symbols('X y t r v')  # v = u = lambda_1
# (2) partial fractions numeric check
mp.mp.dps=40
w=[mp.mpc(random.random()+.3,random.random()) for _ in range(3)]; w.append(1/(w[0]*w[1]*w[2]))
A=sum(w); E=sum(w[i]*w[j] for i in range(4) for j in range(i+1,4)); F=sum(w[i]*w[j]*w[k] for i in range(4) for j in range(i+1,4) for k in range(j+1,4))
lam=mp.polyroots([1,0,-E,-2*F,-3],maxsteps=200,extraprec=200)
b=[(A*l**2+2*E*l+3*F+4/l)/(4*l**3-2*E*l-2*F) for l in lam]
# direct Smirnov weighted count W_n
def Wn(n):
    S=[w[i] for i in range(4)]
    for _ in range(n-1):
        tot=sum(S); S=[w[i]*(tot-S[i]) for i in range(4)]
    return sum(S)
print('max err partial fractions', max(abs(Wn(n)-sum(b[i]*lam[i]**n for i in range(4))) for n in range(1,12)))
# (7): A=uX, F=u^3 y, E=u^2(1-2y-3t), u=t^(-1/4)
u=t**s.Rational(-1,4)
Ae=u*X; Ee=u**2*(1-2*y-3*t); Fe=u**3*y
J=s.Matrix([[s.diff(f,a) for a in (X,y,t)] for f in (Ae,Ee,Fe)]).det()
# V = u^6 sqrt(Delta): so Omega = J dXdydt/(u^6 sqrtD); claim = (1/2)(1+y+3t)/(t sqrtD)
print('type4 Jacobian ratio:', s.simplify(J/u**6/((1+y+3*t)/(2*t))))
# (10) type31: z=u^-4, e=1+r+r^2+3z/r, f=-(1+r)(r+3z/r)/2, t=z/r
# coordinates (X,r,t): u = z^(-1/4) = (t r)^(-1/4)
u=(t*r)**s.Rational(-1,4); z=t*r
e=1+r+r**2+3*z/r; f=-(1+r)*(r+3*z/r)/2
Ae=u*X; Ee=u**2*e; Fe=u**3*f
J=s.Matrix([[s.diff(g,a) for a in (X,r,t)] for g in (Ae,Ee,Fe)]).det()
Jc=(r-1)*(r-3*t+2)*(2*r**2+r-3*t)/(2*r)
print('type31 Jacobian ratio:', s.simplify(J/u**6/(Jc/(4*t))))
# check type-31 root conditions: u and u r are roots of p(x)=x^4-E x^2-2F x-3
for root in (u, u*r):
    print('root cond', s.simplify(root**4-Ee*root**2-2*Fe*root-3))
# check e4 of normalized quartic: s^4 - X s^3 + e s^2 - f s + t r  => prod w_i/u = 1/u^4 = z = t r ok
