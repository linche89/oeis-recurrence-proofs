"""Exact check of the Vieta relations (3) for A215562 (paper, Lemma 3.2).
Kernel (up to sign): b u^6 + a u^4 - u^3 + c u^2 + d; monic form has e1=0,e2=a/b,e3=1/b,e4=c/b,e5=0,e6=d/b.
Small roots have elementary symmetric functions s1,s2,s3 with s3=dE (from the kernel argument);
large roots t1,t2,t3.  We check: with t1=-s1, t3=1/(bE), t2=-s2/q (q=bdE^2) the relations e1,e5,e6 hold
identically, and e2,e3,e4 are equivalent to the three relations displayed in (3)."""
import sympy as sp
a,b,c,d,E,s1,s2=sp.symbols('a b c d E s1 s2')
q=b*d*E**2
S=[1,s1,s2,d*E]; T=[1,-s1,-s2/q,1/(b*E)]
e=[sp.expand(sum(S[i]*T[k-i] for i in range(4) if 0<=k-i<=3)) for k in range(7)]
target=[1,0,a/b,1/b,c/b,0,d/b]
assert sp.simplify(e[1])==0 and sp.simplify(e[5]-0)==0 and sp.simplify(e[6]-d/b)==0
print('e1=0, e5=0, e6=d/b hold identically')
# (3): s1^2 = (q-1)/q s2 - a/b ; s2^2 = q(1-q)/(bE) s1 - q c/b ; s1 s2 = q(q+1-E)/(bE(q+1))
r2=sp.simplify((e[2]-a/b) - (-(s1**2-((q-1)/q*s2-a/b))))
r3=sp.simplify(sp.solve(sp.Eq(e[3],1/b),s1*s2) if False else 0)
# e3 = 1/b  <=>  s1 s2 = q(q+1-E)/(bE(q+1))
x=sp.symbols('x')
e3x=sp.expand(e[3]).subs(s1*s2,x)
solx=sp.solve(sp.Eq(e3x,1/b),x)[0]
assert sp.simplify(solx - q*(q+1-E)/(b*E*(q+1)))==0
# e4 = c/b  <=>  s2^2 = q(1-q)/(bE) s1 - qc/b
lhs4=sp.expand(e[4]-c/b)
assert sp.simplify(lhs4*(-q) - (s2**2-(q*(1-q)/(b*E)*s1-q*c/b)))==0
# e2 = a/b  <=>  s1^2 = (q-1)/q s2 - a/b
lhs2=sp.expand(e[2]-a/b)
assert sp.simplify(-lhs2 - (s1**2-((q-1)/q*s2-a/b)))==0
print('PASS: e2,e3,e4 <=> the three relations (3)')
