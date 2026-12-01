"""Fraction-free proof of an Euler left multiple and Mellin recurrence.
Usage: python prove_small_operator_fractionfree.py prefix R D
Identity: S^(m+1) Q = sum_(j=0)^m N_j S^j theta^j L.
Here L is the proved minimal component operator in the theta basis and Q is
the proposed lower-t-degree operator. This is an exact polynomial identity
in the Ore ring Z[t]<theta>, theta f=f theta+t fprime.
"""
import sympy as s,json,sys,time,math
from pathlib import Path
from functools import reduce
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
from integer_poly_fast import enable
print('optional exact GMP acceleration:',enable(),flush=True)
path=Path(__file__).resolve().parent;prefix=sys.argv[1] if len(sys.argv)>1 else 'orbit4';rr=int(sys.argv[2]) if len(sys.argv)>2 else 24;dd=int(sys.argv[3]) if len(sys.argv)>3 else 5
small=json.loads((path/f'{prefix}_small_{rr}_{dd}.json').read_text());base=json.loads((path/f'{prefix}_operator.json').read_text());tic=time.monotonic()
t,T=s.symbols('t T');shift=max(k-next(m for m,c in enumerate(p) if c) for k,p in enumerate(base['coefficients']) if any(p))
expr=s.expand(sum(sum(c*t**m for m,c in enumerate(p))*t**(shift-k)*s.ff(T,k) for k,p in enumerate(base['coefficients'])))
pt=s.Poly(expr,T);q=[s.Poly(pt.nth(i),t) for i in range(pt.degree()+1)];common=reduce(lambda a,b:a.gcd(b),q);q=[v.exquo(common) for v in q]
R,tt=ring('t',ZZ)
def pk(cs):return R.from_dict({(i,):ZZ(c) for i,c in enumerate(cs) if c})
def data(p):return [int(p.get((i,),0)) for i in range(max(p.degree()+1,0))]
L=[pk([int(v.nth(i)) for i in range(max(v.degree()+1,0))]) for v in q];Q=[pk(v) for v in small['coefficients']];r=len(L)-1;m=len(Q)-len(L)
assert m>=0
# A[j] is theta^j L, computed directly with the Ore product rule.
A=[L]
for j in range(m):
 a=A[-1];A.append([tt*a[k].diff(tt)+(a[k-1] if k else R.zero) for k in range(len(a))]+[a[-1]])
# Strip every factor shared by the two leading coefficients. Try Z[t] exact
# division; if a coefficient content obstructs it, the universal S=Lleading
# path remains fraction-free and is just somewhat larger.
gcd=L[-1].gcd(Q[-1]);S=L[-1].exquo(gcd).primitive()[1];Tpoly=L[-1].exquo(S)

def construct(S,Tpoly):
 N=[R.zero]*(m+1)
 rem=Q[:]
 for j in range(m,-1,-1):
  N[j]=rem[r+j].exquo(Tpoly)
  rem=[S*rem[k]-N[j]*A[j][k] for k in range(r+j+1)]
  assert not rem[-1]
  rem.pop()
  print('pseudo-division',j,'numdegree',N[j].degree(),'maxbits',max((abs(int(c)).bit_length() for c in N[j].values()),default=0),'seconds',round(time.monotonic()-tic,3),flush=True)
 assert not any(rem),('Ore product residual',[(k,v.degree()) for k,v in enumerate(rem) if v])
 return N
try:N=construct(S,Tpoly)
except s.polys.polyerrors.ExactQuotientFailed:
 print('using universal integer denominator',flush=True);S=L[-1];Tpoly=R.one;N=construct(S,Tpoly)
print('EXACT FRACTION-FREE ORE IDENTITY PASS',round(time.monotonic()-tic,3),flush=True)
out={'status':'proved exact polynomial Ore identity over Z[t]','basis':'theta=t*d/dt; theta f=f theta+t fprime','identity':'S^(m+1) Q = sum_(j=0)^m N_j S^j theta^j L','base_operator':[data(v) for v in L],'base_prefactor':str(t**shift/common.as_expr()),'S':data(S),'m':m,'N':[data(v) for v in N],'Q':[data(v) for v in Q]}
(path/f'{prefix}_small_{rr}_{dd}_multiplier.json').write_text(json.dumps(out,indent=2));small['status']='proved polynomial left multiple of exact component differential operator';small['multiplier_certificate']=f'{prefix}_small_{rr}_{dd}_multiplier.json';(path/f'{prefix}_small_{rr}_{dd}.json').write_text(json.dumps(small,indent=2))
n=s.symbols('n');D=max(j for row in small['coefficients'] for j,c in enumerate(row) if c);rec=[]
for ell in range(D+1):rec.append(s.Poly(sum(row[D-ell]*(n+ell)**k for k,row in enumerate(small['coefficients'])),n))
gcd=math.gcd(*(int(c) for p in rec for c in p.all_coeffs()));rec=[s.Poly(p.as_expr()/gcd,n) for p in rec]
outrec={'status':'proved optimized component Mellin recurrence','component':prefix,'order':D,'degree':max(p.degree() for p in rec),'valid_n':'n >= 1 for row spectral decomposition; component period identity valid all integers','coefficients':[[int(p.nth(i)) for i in range(p.degree()+1)] for p in rec],'leading_factorization':str(s.factor(rec[-1].as_expr())),'trailing_factorization':str(s.factor(rec[0].as_expr())),'source':f'{prefix}_small_{rr}_{dd}.json'}
(path/f'{prefix}_recurrence_order{D}.json').write_text(json.dumps(outrec,indent=2));print('MELLIN recurrence order',D,'degree',outrec['degree']);print('leading',outrec['leading_factorization'])
