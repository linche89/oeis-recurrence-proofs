"""Independent exact replay of the type-22 spectral-component certificate.
No modular arithmetic, numerical interpolation, or guessed-series comparison is
used by this verifier.  This proves a component relation, not the full A264947
recurrence without the other components and the Mellin/trace bridge.
"""
import json,time,math
from pathlib import Path
import sympy as s
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
path=Path(__file__).resolve().parent;tic=time.monotonic()
X,y,t=s.symbols('X y t')
cn=json.loads((path/'connection22.json').read_text())
certpath=path/'orbit22_certificate.json'
oppath=path/'orbit22_operator.json'
cert=json.loads(certpath.read_text())
op=json.loads(oppath.read_text())
D=s.Poly(s.sympify(cn['Delta']),X)
# Check the connection against the original discriminant, not just saved matrices.
u,q=s.symbols('u q')
e=q*q-1+3*t;f=-q*(1+3*t)/2
trueD=s.Poly(s.discriminant(u**4-q*X*u**3+e*u*u-f*u+t,u),q)
assert all(m[0]%2==0 for m,c in trueD.terms())
trueD=sum(c*y**(m[0]//2) for m,c in trueD.terms())
assert D==s.Poly(trueD,X)
Npair=s.Poly(s.resultant(u*u-q*u+1,q*X*u**3+2*e*u*u+3*f*u+4*t,u),q)
assert all(m[0]%2==0 for m,c in Npair.terms())
Npair=sum(c*y**(m[0]//2) for m,c in Npair.terms())
assert s.expand(Npair-s.sympify(cn['N']))==0
Hq=(1+3*t)**2+2*(1-3*t)*q*q
assert s.factor(s.diff(e,q)*s.diff(f,t)-s.diff(e,t)*s.diff(f,q)-(3*s.diff(e,q)*f-2*e*s.diff(f,q))/(4*t)-Hq/(4*t))==0
assert s.factor(s.resultant(u*u-q*u+1,u*u+q*u-3*t,u)-Hq)==0
print('PASS normalized spectral pair, discriminant and full Mellin Jacobian',round(time.monotonic()-tic,3),flush=True)
for var in [y,t]:
 for i in range(3):
  R=sum(s.sympify(cn['connections'][str(var)][i][j])*X**j for j in range(3))
  S=s.sympify(cn['certificates'][str(var)][i])
  identity=-X**i*s.diff(D.as_expr(),var)/2-R*D.as_expr()-s.diff(S,X)*D.as_expr()+S*s.diff(D.as_expr(),X)/2
  assert s.cancel(identity)==0,(var,i)
print('PASS all six original elliptic connection identities',round(time.monotonic()-tic,3),flush=True)
K=QQ.frac_field('t');tt=K.field.gens[0];R,yy=ring('y',K)
H=(1+3*t)**2+2*(1-3*t)*y
Bp=(9*t*t-10*t+1)*y*y+(-96*t*t+32*t)*y+256*t*t
Gexpr=s.expand(y*(y-4)*(y+12*t)*H*Bp*t*(t-1)*(9*t-1)/9)
G=R.from_expr(Gexpr);Gp=G.diff(yy)
def conv(expr):return R.from_expr(s.cancel(expr))
My=[[conv(s.sympify(v)*Gexpr) for v in row] for row in cn['connections']['y']]
Mt=[[conv(s.sympify(v)*Gexpr) for v in row] for row in cn['connections']['t']]
def dt(p):return R.from_dict({m:c.diff(tt) for m,c in p.items() if c.diff(tt)})
Gt=dt(G)
def mv(v,M):return [sum((v[i]*M[i][j] for i in range(3)),R.zero) for j in range(3)]
def rat(pair):
 n,d=pair;return sum((K(c)*tt**i for i,c in enumerate(n)),K.zero)/sum((K(c)*tt**i for i,c in enumerate(d)),K.zero)
def readform(f):return [R.from_dict({(j,):rat(c) for j,c in enumerate(pol) if c[0]}) for pol in f['numerator']]
forms={f['name']:readform(f) for f in cert['forms']}
# Original X-polynomial reduction, including its exact primitive.
dc=[D.nth(i) for i in range(5)]
R3=-(dc[1]+2*dc[2]*X+3*dc[3]*X*X)/(4*dc[4]);R4=-(dc[0]+s.Rational(3,2)*dc[1]*X+2*dc[2]*X*X+s.Rational(5,2)*dc[3]*R3)/(3*dc[4])
h=s.Poly(Npair**2,X);hr=h.nth(0)+h.nth(1)*X+h.nth(2)*X*X+h.nth(3)*R3+h.nth(4)*R4
Sx=h.nth(4)*X/(3*dc[4])+h.nth(3)/(2*dc[4])-5*h.nth(4)*dc[3]/(12*dc[4]**2)
assert s.cancel(h.as_expr()-hr-s.diff(Sx,X)*D.as_expr()-Sx*s.diff(D.as_expr(),X)/2)==0
Nraw=[conv(s.Poly(hr,X).nth(i)*Gexpr**3/((y-4)**2*H)) for i in range(3)]
B=forms['binit'];F=forms['f0'];BM=mv(B,My)
assert all(Nraw[i]-F[i]*G**2-B[i].diff(yy)*G+2*B[i]*Gp-BM[i]==0 for i in range(3))
print('PASS original amplitude and initial exact reduction',round(time.monotonic()-tic,3),flush=True)
for k in range(6):
 F=forms[f'f{k}'];N=forms[f'f{k+1}'];B=forms[f'b{k}'];FM=mv(F,Mt);BM=mv(B,My)
 residual=[dt(F[i])*G-F[i]*Gt+FM[i]-N[i]*G-B[i].diff(yy)*G+B[i]*Gp-BM[i] for i in range(3)]
 assert all(not v for v in residual),k
 print('PASS exact derivative / Hermite identity',k,round(time.monotonic()-tic,3),flush=True)
relations=list(map(rat,cert['relation']));assert len(relations)==13
operator=[sum((K(c)*tt**i for i,c in enumerate(pol)),K.zero) for pol in op['coefficients']]
assert len(operator)==7 and operator[-1]
assert all(operator[k]/operator[-1]==relations[k] for k in range(7))
res=[sum((forms[f'f{k}'][i]*operator[k] for k in range(7)),R.zero) for i in range(3)]
idx=7
for i in range(3):
 for j in range(3-i):
  B=[R.zero]*3;B[i]=yy**j;BM=mv(B,My);scale=relations[idx]*operator[-1];idx+=1
  res=[res[k]+(B[k].diff(yy)*G+BM[k])*scale for k in range(3)]
assert all(not v for v in res)
assert op['degrees']==[55,59,60,61,62,63,64]
print('PASS final exact polynomial operator relation',round(time.monotonic()-tic,3),flush=True)
# This read-only checker deliberately reads only the frozen formal artifacts.
print('ALL EXACT CHECKS PASS; component order 6, t-degree 64',round(time.monotonic()-tic,3),flush=True)
