"""Convert the exactly proved type-31 operator into a forward P-recurrence."""
from pathlib import Path
import json,math
import sympy as s
path=Path(__file__).resolve().parent
op=json.loads((path/'orbit31_operator.json').read_text())
lo=min(k-m for k,p in enumerate(op['coefficients']) for m,c in enumerate(p) if c)
hi=max(k-m for k,p in enumerate(op['coefficients']) for m,c in enumerate(p) if c)
order=hi-lo;degree=op['order'];rows=[[0]*(degree+1) for _ in range(order+1)]
fall={}
for ell in range(order+1):
    p=[1];fall[ell,0]=p[:]
    for k in range(1,degree+1):
        c=ell-k+1;q=[0]*(len(p)+1)
        for i,a in enumerate(p):q[i]+=c*a;q[i+1]+=a
        p=q;fall[ell,k]=p[:]
for k,pol in enumerate(op['coefficients']):
    for m,c in enumerate(pol):
        if c:
            ell=k-m-lo
            for i,a in enumerate(fall[ell,k]):rows[ell][i]+=c*a
content=math.gcd(*(c for row in rows for c in row));rows=[[c//content for c in row] for row in rows]
for row in rows:
    while row and not row[-1]:row.pop()
assert rows[0] and rows[-1]
n=s.symbols('n');leading=s.Poly.from_list(rows[-1][::-1],n);trailing=s.Poly.from_list(rows[0][::-1],n)
out={'status':'proved type-31 spectral component P-recurrence by exact certificate and Mellin bridge',
     'order':order,'degree':max(map(len,rows))-1,'coefficients':rows,
     'coefficient_convention':'sum_j c_j(n) B31(n+j)=0, coefficients in ascending powers of n',
     'valid_indices':'all n >= 1 for the original spectral component',
     'mellin_shiftlo':lo,'mellin_shifthi':hi,'integer_content_removed':content,
     'leading_factorization':str(s.factor(leading.as_expr())),
     'trailing_factorization':str(s.factor(trailing.as_expr()))}
shifted=s.Poly(leading.as_expr().subs(n,n+1),n)
cs=shifted.all_coeffs();out['leading_has_no_positive_integer_zero_by_uniform_sign']=all(c>0 for c in cs) or all(c<0 for c in cs)
(path/f'orbit31_recurrence_order{order}.json').write_text(json.dumps(out,indent=2)+'\n')
print('order',order,'degree',out['degree'],'all-positive-index nonsingularity',out['leading_has_no_positive_integer_zero_by_uniform_sign'])
print('leading',out['leading_factorization'])
