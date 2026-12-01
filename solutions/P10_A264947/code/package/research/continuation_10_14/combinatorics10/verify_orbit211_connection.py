#!/usr/bin/env python3
import sympy as s,json,time
from pathlib import Path
path=Path(__file__).resolve().parent;tic=time.monotonic();X,z,r=s.symbols('X z r')
setup=json.loads((path/'orbit211_setup.json').read_text());data=json.loads((path/'orbit211_connection_fast.json').read_text())
D=s.sympify(setup['Dtilde']);DP=s.Poly(D,X,z,r);Dx=DP.diff(X)
qs=[z-r*r,9*z-r*r,3*z-r*r-2*r,3*z-2*r**3-r*r,
    12*z+r*(r+1)**2,(r-3)**2*z-r*r*(r+1)**2,(3*r-1)**2*z-r*r*(r+1)**2]
for name,var in [('z',z),('r',r)]:
    den=(4*r*z if name=='z' else 2*r**3*(r-1))*s.prod(qs)
    denp=s.Poly(den,X,z,r)
    for i in range(3):
        R=0
        for j in range(3):
            num=s.cancel(s.sympify(data['connections'][name][i][j])*den)
            assert s.denom(num)==1;R+=num*X**j
        cert=s.Poly(s.sympify(data['certificates'][name][i]),X)
        S=0
        for (k,),c in cert.terms():
            num=s.cancel(c*den);assert s.denom(num)==1;S+=num*X**k
        RP=s.Poly(R,X,z,r);SP=s.Poly(S,X,z,r)
        residual=-s.Poly(X**i/2,X,z,r)*DP.diff(var)*denp-RP*DP-SP.diff(X)*DP+SP*Dx/2
        assert residual.is_zero,(name,i)
        print('PASS exact connection and dX certificate',name,i,time.monotonic()-tic,flush=True)
print('PASS all six symbolic Gauss--Manin identities')
