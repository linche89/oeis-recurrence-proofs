"""Six exact elliptic connection identities for the actual type-31 quartic."""
import json,time
from pathlib import Path
import sympy as s
path=Path(__file__).resolve().parent;tic=time.monotonic()
X,r,t,u=s.symbols('X r t u')
data=json.loads((path/'connection.json').read_text())
poles=json.loads((path/'poles.json').read_text())
e=1+r+r*r+3*t;f=-(1+r)*(r+3*t)/2
D=s.Poly(s.discriminant(u**4-X*u**3+e*u*u-f*u+r*t,u),X,r,t,domain=s.QQ)
assert D==s.Poly(s.sympify(data['Delta']),X,r,t,domain=s.QQ)
G=s.sympify(poles['G']);den=4*t*G;denp=s.Poly(den,X,r,t,domain=s.QQ)
for name,var in [('r',r),('t',t)]:
    for i in range(3):
        RP=0
        for j in range(3):RP+=s.cancel(s.sympify(data['connections'][name][i][j])*den)*X**j
        S0=s.Poly(s.sympify(data['certificates'][name][i]),X)
        SP=sum(s.cancel(c*den)*X**m[0] for m,c in S0.terms())
        RP=s.Poly(RP,X,r,t,domain=s.QQ);SP=s.Poly(SP,X,r,t,domain=s.QQ)
        residual=-s.Poly(X**i/2,X,r,t)*D.diff(var)*denp-RP*D-SP.diff(X)*D+SP*D.diff(X)/2
        assert residual.is_zero,(name,i)
        print('PASS exact original connection / X primitive',name,i,round(time.monotonic()-tic,2),flush=True)
print('ALL SIX CONNECTIONS PASS',round(time.monotonic()-tic,2),flush=True)
