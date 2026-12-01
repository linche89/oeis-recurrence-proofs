"""Exact symbolic check of the Vieta elimination for A215570 (paper, Lemma 3.3).
Roots of a u^4 + b u^3 - u^2 + c u + d: small r1,r2 (p=r1 r2, v=r1+r2), large s1,s2 (t=s1 s2, w=s1+s2).
From the kernel argument p=-dE.  Vieta: e1=v+w=-b/a, e2=p+t+vw=-1/a, e3=pw+tv=-c/a, e4=pt=d/a.
We solve e4,e1,e3 for t,w,v and check that e2 becomes equation (1) times an explicit nonzero factor."""
import sympy as sp
a,b,c,d,E=sp.symbols('a b c d E')
p=-d*E
t=sp.together((d/a)/p)                      # from e4
v,w=sp.symbols('v w')
sol=sp.solve([sp.Eq(v+w,-b/a), sp.Eq(p*w+t*v,-c/a)],[v,w],dict=True)[0]
vv,ww=sp.simplify(sol[v]),sp.simplify(sol[w])
print('t =',sp.factor(t),'  v =',sp.factor(vv))
e2=sp.together(p+t+vv*ww+1/a)
X,Y,H=a*d,b*c,a*c**2+d*b**2
eq1=(1-E+X*E**2)*(1-X*E**2)**2+Y*E**2*(1+X*E**2)+H*E**3
ratio=sp.factor(sp.cancel(e2/eq1))
print('e2 / eq(1) =',ratio)
assert sp.cancel(e2-ratio*eq1)==0
print('PASS: e2 = (explicit factor) * equation (1)')
