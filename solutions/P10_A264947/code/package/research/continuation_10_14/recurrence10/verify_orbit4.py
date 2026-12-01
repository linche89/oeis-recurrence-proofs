"""Independent exact replay of the type-4 spectral-component certificate.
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
cn=json.loads((path/'orbit4_connection.json').read_text())
cert=json.loads((path/'orbit4_certificate.json').read_text())
op=json.loads((path/'orbit4_operator.json').read_text())
D=s.Poly(s.sympify(cn['Delta']),X)
# Check the connection against the original discriminant, not just saved matrices.
u=s.symbols('u');assert D==s.Poly(s.discriminant(u**4-X*u**3+(1-2*y-3*t)*u*u-y*u+t,u),X)
for var in [y,t]:
 for i in range(3):
  R=sum(s.sympify(cn['connections'][str(var)][i][j])*X**j for j in range(3))
  S=s.sympify(cn['certificates'][str(var)][i])
  identity=-X**i*s.diff(D.as_expr(),var)/2-R*D.as_expr()-s.diff(S,X)*D.as_expr()+S*s.diff(D.as_expr(),X)/2
  assert s.cancel(identity)==0,(var,i)
print('PASS all six original elliptic connection identities',round(time.monotonic()-tic,3),flush=True)
K=QQ.frac_field('t');tt=K.field.gens[0];R,yy=ring('y',K)
qs=[y+3*t+1,y*y+4*t*y+4*t*t-4*t,y*y+12*t*y+36*t*t-4*t,8*y**3+(36*t-1)*y*y+(54*t*t-30*t)*y+27*t**3+18*t*t+3*t]
Gexpr=s.expand(s.prod(qs));G=R.from_expr(Gexpr);Gp=G.diff(yy)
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
h=s.Poly((X+2-y-2*t)**4,X);hr=h.nth(0)+h.nth(1)*X+h.nth(2)*X*X+h.nth(3)*R3+h.nth(4)*R4
Sx=h.nth(4)*X/(3*dc[4])+h.nth(3)/(2*dc[4])-5*h.nth(4)*dc[3]/(12*dc[4]**2)
assert s.cancel(h.as_expr()-hr-s.diff(Sx,X)*D.as_expr()-Sx*s.diff(D.as_expr(),X)/2)==0
Nraw=[conv(s.Poly(hr,X).nth(i)*(Gexpr/(2*(y+3*t+1)))**3) for i in range(3)]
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
assert op['degrees']==[-1,22,23,24,25,26,27]
print('PASS final exact polynomial operator relation',round(time.monotonic()-tic,3),flush=True)
# Do not confuse a checked component identity with a full-sequence recurrence.
print('ALL EXACT CHECKS PASS; component order 6, t-degree 27',round(time.monotonic()-tic,3),flush=True)
