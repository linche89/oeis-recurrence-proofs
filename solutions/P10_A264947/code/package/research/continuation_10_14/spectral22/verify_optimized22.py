"""Read-only exact verification of the frozen type22 integer Ore certificate.

Unlike the construction script this checker reads every stored multiplier
N_j, performs no polynomial division or reconstruction, and verifies the
complete polynomial identity by Horner evaluation. All inputs are formal
artifacts, not the discarded discovery candidates or modular jets.
"""
import json,time,math,sys,hashlib
from pathlib import Path
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
from integer_poly_fast import enable
sys.set_int_max_str_digits(0)
path=Path(__file__).resolve().parent;tic=time.monotonic()
print('optional exact GMP acceleration',enable(),flush=True)
base=json.loads((path/'orbit22_operator.json').read_text())
small=json.loads((path/'orbit22_small_54_12.json').read_text())
cert=json.loads((path/'orbit22_small_54_12_multiplier.json').read_text())
rec=json.loads((path/'orbit22_recurrence_order12.json').read_text())
positive=json.loads((path/'optimized_verification22.json').read_text())
R,t=ring('t',ZZ)
def pk(cs):return R.from_dict({(i,):ZZ(c) for i,c in enumerate(cs) if c})
# Independent integer falling-factorial conversion of the original D operator.
shift=2;coeff=base['coefficients'];size=max(i+shift-k for k,p in enumerate(coeff) for i,c in enumerate(p) if c)+1
q=[[0]*size for _ in coeff];fall=[1]
for k,p in enumerate(coeff):
 if k:
  old=fall;fall=[0]*(k+1)
  for j,c in enumerate(old):fall[j]-=(k-1)*c;fall[j+1]+=c
 for i,c in enumerate(p):
  if c:
   assert i+shift-k>=0
   for j,v in enumerate(fall):q[j][i+shift-k]+=c*v
L=[pk(p) for p in q];Q=[pk(p) for p in small['coefficients']]
assert L==[pk(p) for p in cert['base_operator']]
assert Q==[pk(p) for p in cert['Q']]
assert cert['base_prefactor']=='t**2'
S=pk(cert['S']);Ns=[pk(p) for p in cert['N']];m=cert['m'];r=len(L)-1
assert r==6 and m==48 and len(Ns)==m+1 and len(Q)==r+m+1 and S
# theta^j L from the Ore Leibniz rule.
A=[L]
for j in range(m):
 a=A[-1];A.append([t*a[k].diff(t)+(a[k-1] if k else R.zero) for k in range(len(a))]+[a[-1]])
# Horner form of S^(m+1) Q - sum_j N_j S^j theta^j L.
rem=Q[:]
for j in range(m,-1,-1):
 rem=[S*rem[k]-Ns[j]*A[j][k] for k in range(r+j+1)]
 assert not rem[-1],('highest Ore coefficient',j)
 rem.pop()
 if j%8==0:print('PASS stored integer multiplier step',j,round(time.monotonic()-tic,3),flush=True)
assert not any(rem)
print('PASS complete integer Ore identity',round(time.monotonic()-tic,3),flush=True)
# Mellin integration by parts maps t^a theta^k to (n-a)^k I_(n-a).
d=12;got=[]
for ell in range(d+1):
 row=[0]*len(small['coefficients'])
 for k,coef in enumerate(small['coefficients']):
  for j in range(k+1):row[j]+=coef[d-ell]*math.comb(k,j)*ell**(k-j)
 got.append(row)
content=math.gcd(*(c for row in got for c in row));got=[[c//content for c in row] for row in got]
assert all(pk(a)==pk(b) for a,b in zip(got,rec['coefficients']))
assert rec['order']==12 and rec['degree']==54
P=pk(positive['P48_ascending']);lead=-(t+11)*(t+12)**2*(t+14)*(t+18)*(t+19)*P
assert lead==pk(rec['coefficients'][-1])
shifted=[sum(math.comb(k,j)*int(P.get((k,),0)) for k in range(j,49)) for j in range(49)]
assert shifted==positive['P48_shift_by_one_ascending'] and all(c>0 for c in shifted)
print('PASS exact Mellin coefficients and nonsingularity for n>=1',round(time.monotonic()-tic,3),flush=True)
files=['orbit22_operator.json','orbit22_small_54_12.json','orbit22_small_54_12_multiplier.json','orbit22_recurrence_order12.json']
summary={'result':'PASS','arithmetic':'exact integer polynomial arithmetic; no discovery data','seconds':round(time.monotonic()-tic,3),'checks':['original D to theta conversion','frozen multiplier matches both formal operators','complete S^49 Q = sum_j N_j S^j theta^j L identity','all 13 Mellin recurrence coefficients','strict positivity after shifting the residual leading polynomial by one'],'sha256':{name:hashlib.sha256((path/name).read_bytes()).hexdigest() for name in files}}
(path/'optimized_replay22.json').write_text(json.dumps(summary,indent=2))
print('ALL OPTIMIZED TYPE22 CHECKS PASS',flush=True)
