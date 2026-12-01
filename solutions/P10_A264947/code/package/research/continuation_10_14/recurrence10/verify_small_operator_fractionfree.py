"""Replay an optimized component certificate using only integer polynomials.
Run: python verify_small_operator_fractionfree.py prefix EulerOrder tDegree
Does not run modular guessing, lifting, or Ore division.
"""
import sympy as s,json,sys,time,math
from pathlib import Path
from functools import reduce
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
path=Path(__file__).resolve().parent;prefix=sys.argv[1] if len(sys.argv)>1 else 'orbit4';rr=int(sys.argv[2]) if len(sys.argv)>2 else 24;dd=int(sys.argv[3]) if len(sys.argv)>3 else 5
base=json.loads((path/f'{prefix}_operator.json').read_text());small=json.loads((path/f'{prefix}_small_{rr}_{dd}.json').read_text());cert=json.loads((path/f'{prefix}_small_{rr}_{dd}_multiplier.json').read_text());rec=json.loads((path/f'{prefix}_recurrence_order{dd}.json').read_text());tic=time.monotonic()
t,T=s.symbols('t T');shift=max(k-next(m for m,c in enumerate(p) if c) for k,p in enumerate(base['coefficients']) if any(p))
expr=s.expand(sum(sum(c*t**m for m,c in enumerate(p))*t**(shift-k)*s.ff(T,k) for k,p in enumerate(base['coefficients'])))
pt=s.Poly(expr,T);q=[s.Poly(pt.nth(i),t) for i in range(pt.degree()+1)];common=reduce(lambda a,b:a.gcd(b),q);q=[v.exquo(common) for v in q]
assert [[int(v.nth(i)) for i in range(max(v.degree()+1,0))] for v in q]==cert['base_operator']
def strip(v):
 v=v[:]
 while v and not v[-1]:v.pop()
 return v
assert cert['Q']==list(map(strip,small['coefficients']));assert small['order']==rr;assert small['degree']==dd
R,tt=ring('t',ZZ)
def pk(cs):return R.from_dict({(i,):ZZ(c) for i,c in enumerate(cs) if c})
L=list(map(pk,cert['base_operator']));Q=list(map(pk,cert['Q']));S=pk(cert['S']);N=list(map(pk,cert['N']));m=cert['m'];assert S and m==rr-(len(L)-1) and len(N)==m+1
A=[L]
for j in range(m):
 a=A[-1];A.append([tt*a[k].diff(tt)+(a[k-1] if k else R.zero) for k in range(len(a))]+[a[-1]])
sp=[R.one]
for j in range(m+1):sp.append(sp[-1]*S)
B=[N[j]*sp[j] for j in range(m+1)]
for k in range(len(Q)):
 residual=sp[m+1]*Q[k]
 for j in range(m+1):
  if k<len(A[j]):residual-=B[j]*A[j][k]
 assert not residual,('Ore product',k)
print('PASS exact supplied Ore multiplication certificate',round(time.monotonic()-tic,3),flush=True)
n=s.symbols('n');computed=[]
for ell in range(dd+1):computed.append(s.Poly(sum(row[dd-ell]*(n+ell)**k for k,row in enumerate(small['coefficients'])),n))
gcd=math.gcd(*(int(c) for p in computed for c in p.all_coeffs()));computed=[s.Poly(p.as_expr()/gcd,n) for p in computed]
assert [[int(p.nth(i)) for i in range(p.degree()+1)] for p in computed]==rec['coefficients'];assert rec['order']==dd and rec['degree']==rr
leadshift=s.Poly(computed[-1].as_expr().subs(n,n+1),n)
# A positive shift polynomial is a direct all-index nonsingularity certificate.
assert all(c>0 for c in leadshift.all_coeffs())
print('PASS Mellin conversion; leading coefficient positive for every n>=1',round(time.monotonic()-tic,3),flush=True)
print('ALL OPTIMIZED COMPONENT CHECKS PASS; recurrence order',dd,'degree',rr,flush=True)
