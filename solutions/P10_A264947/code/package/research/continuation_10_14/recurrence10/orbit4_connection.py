import sympy as s,json,time
from pathlib import Path
X,y,t,u=s.symbols('X y t u');tic=time.monotonic()
D=s.Poly(s.discriminant(u**4-X*u**3+(1-2*y-3*t)*u**2-y*u+t,u),X)
dp=D.diff()
cols=[s.Poly(X**k,X)*D for k in range(3)]
cols += [s.Poly(k*X**(k-1) if k else 0,X)*D-s.Poly(X**k,X)*dp/2 for k in range(4)]
M=s.Matrix([[p.nth(k) for p in cols] for k in range(7)]).to_DM().convert_to(s.QQ.poly_ring(y,t))
targets=[s.Poly(-X**k*s.diff(D.as_expr(),v)/2,X) for v in [y,t] for k in range(3)]
B=s.Matrix([[p.nth(k) for p in targets] for k in range(7)]).to_DM().convert_to(M.domain)
print('prepared',time.monotonic()-tic,flush=True)
N,d=M.inv_den();sol=N.matmul(B).to_Matrix();den=M.domain.to_sympy(d)
print('solved',time.monotonic()-tic,flush=True)
out={'Delta':str(D.as_expr()),'connections':{},'certificates':{}}
for vi,var in enumerate([y,t]):
 C=[];cert=[]
 for k in range(3):
  vals=[s.factor(s.cancel(sol[j,3*vi+k]/den)) for j in range(7)]
  R=sum(vals[j]*X**j for j in range(3));S=sum(vals[j+3]*X**j for j in range(4))
  assert s.cancel(targets[3*vi+k].as_expr()-R*D.as_expr()-s.diff(S,X)*D.as_expr()+S*dp.as_expr()/2)==0
  C.append(list(map(str,vals[:3])));cert.append(str(S))
 out['connections'][str(var)]=C;out['certificates'][str(var)]=cert
 print('checked',var,time.monotonic()-tic,flush=True)
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2))
print('saved',time.monotonic()-tic)
