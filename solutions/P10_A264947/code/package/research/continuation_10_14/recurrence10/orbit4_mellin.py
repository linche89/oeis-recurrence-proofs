"""Convert the proved component differential identity to an exact P-recurrence.
The Mellin/finite-cover trace argument is explained in orbit4_proof.md.
"""
from pathlib import Path
import json,math
import sympy as s
path=Path(__file__).resolve().parent;op=json.loads((path/'orbit4_operator.json').read_text());n=s.symbols('n')
shiftlo=min(k-m for k,p in enumerate(op['coefficients']) for m,c in enumerate(p) if c)
shifthi=max(k-m for k,p in enumerate(op['coefficients']) for m,c in enumerate(p) if c)
rec=[s.S.Zero]*(shifthi-shiftlo+1)
for k,p in enumerate(op['coefficients']):
 for m,c in enumerate(p):
  if c:
   ell=k-m-shiftlo
   rec[ell]+=c*s.ff(n+ell,k)
rec=[s.Poly(s.expand(p),n) for p in rec]
g=math.gcd(*(int(c) for p in rec for c in p.all_coeffs()));rec=[s.Poly(p.as_expr()/g,n) for p in rec]
# Direct coefficient-level reconstruction of the integrated adjoint.
for k,p in enumerate(op['coefficients']):
 for m,c in enumerate(p):
  if c:
   assert s.expand((-1)**k*s.ff(m-n+shiftlo-1,k)-s.ff(n+k-m-shiftlo,k))==0
out={'status':'proved type-4 spectral component recurrence, via the finite-cover Mellin identity; not a recurrence of the full sequence alone','sequence':'B4(n) = period trace of sum_i b_i(w)^4 lambda_i(w)^(4n), on one fixed allowed Laurent torus','valid_indices':'all integers n for the component period; apply n >= 1 to the original W_n spectral decomposition','order':len(rec)-1,'degree':max(p.degree() for p in rec),'coefficient_convention':'sum_j r_j(n) B4(n+j)=0; each r_j is stored in ascending powers of n','coefficients':[[int(p.nth(i)) for i in range(p.degree()+1)] for p in rec],'gcd_removed':g,'mellin_shiftlo':shiftlo,'mellin_shifthi':shifthi,'leading_factorization':str(s.factor(rec[-1].as_expr())),'trailing_factorization':str(s.factor(rec[0].as_expr()))}
(path/'orbit4_recurrence.json').write_text(json.dumps(out,indent=2));print('order',out['order'],'degree',out['degree']);print('leading',out['leading_factorization']);print('trailing',out['trailing_factorization'])
