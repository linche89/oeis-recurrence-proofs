import sympy as s,json,time
from pathlib import Path
path=Path(__file__).resolve().parent;r,z,lam=s.symbols('r z lam');tic=time.monotonic()
d=json.loads((path/'orbit211_connection_fast.json').read_text())
C=s.Matrix([[s.sympify(x) for x in row] for row in d['connections']['z']])
poles=[s.S(0),r*r,r*r/9,(r*r+2*r)/3,(2*r**3+r*r)/3,
       -r*(r+1)**2/12,r*r*(r+1)**2/(r-3)**2,r*r*(r+1)**2/(3*r-1)**2]
out={'poles':[]}
for beta in poles:
    R=C.applyfunc(lambda f:s.factor(s.cancel(f*(z-beta)).subs(z,beta)))
    cp=s.factor(R.charpoly(lam).as_expr())
    nil=(R**3).applyfunc(s.cancel)==s.zeros(3)
    out['poles'].append({'pole':str(beta),'residue':[[str(x) for x in row] for row in R.tolist()],
                         'characteristic':str(cp),'nilpotent3':nil})
    print('pole',beta,'char',cp,'nil',nil,time.monotonic()-tic,flush=True)
    (path/'orbit211_poles.json').write_text(json.dumps(out,indent=2))
Ri=s.zeros(3)
for i in range(3):
    for j in range(3):
        f=s.cancel(C[i,j]*z**(j-i+1));a,b=s.fraction(f);pa,pb=s.Poly(a,z),s.Poly(b,z)
        assert pa.degree()<=pb.degree()
        Ri[i,j]=s.cancel(pa.LC()/pb.LC()) if pa.degree()==pb.degree() else 0
        if i==j:Ri[i,j]-=i
out['infinity']={'basis':'omega_i/z^i','matrix':[[str(s.factor(x)) for x in row] for row in Ri.tolist()],
                 'characteristic':str(s.factor(Ri.charpoly(lam).as_expr()))}
print('infinity',out['infinity'],flush=True)
(path/'orbit211_poles.json').write_text(json.dumps(out,indent=2))
