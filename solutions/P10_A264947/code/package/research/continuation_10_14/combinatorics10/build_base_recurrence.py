#!/usr/bin/env python3
"""Convert the already proved 211 ODE into its literal Mellin recurrence."""
import sympy as s,json,math
from functools import reduce
from pathlib import Path
path=Path(__file__).resolve().parent
base=json.loads((path/'orbit211_operator.json').read_text())
t,T,n=s.symbols('t T n')
shift=max(k-next(m for m,c in enumerate(p) if c) for k,p in enumerate(base['coefficients']) if any(p))
expr=s.expand(sum(sum(c*t**m for m,c in enumerate(p))*t**(shift-k)*s.ff(T,k)
                  for k,p in enumerate(base['coefficients'])))
pt=s.Poly(expr,T);q=[s.Poly(pt.nth(i),t) for i in range(pt.degree()+1)]
common=reduce(s.gcd,q);q=[v.exquo(common) for v in q]
D=max(p.degree() for p in q)
rec=[s.Poly(sum(q[k].nth(D-ell)*(n+ell)**k for k in range(len(q))),n) for ell in range(D+1)]
content=math.gcd(*(int(c) for p in rec for c in p.all_coeffs()))
rec=[s.Poly(p.as_expr()/content,n) for p in rec]
out={'status':'proved component Mellin recurrence from exact base ODE','component':'orbit211',
 'order':D,'degree':max(p.degree() for p in rec),
 'valid_n':'n >= 1 for row spectral decomposition; closed-cycle Mellin identity valid all integers',
 'coefficients':[[int(p.nth(i)) for i in range(p.degree()+1)] if p else [] for p in rec],
 'source':'orbit211_operator.json','theta_prefactor':str(t**shift/common.as_expr()),
 'meaning':'sum_{ell=0}^order r_ell(n) I_(n+ell)=0',
 'leading_factorization':str(s.factor(rec[-1].as_expr())),
 'trailing_factorization':str(s.factor(rec[0].as_expr()))}
(path/f'orbit211_recurrence_order{D}.json').write_text(json.dumps(out,indent=2)+'\n')
print('proved component Mellin recurrence',D,out['degree'])
print('leading',out['leading_factorization']);print('trailing',out['trailing_factorization'])
