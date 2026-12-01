"""Exact verification in Z[t,r] of the complete type-31 component certificate.
Modular discovery, interpolation and finite sequence tests are not proof inputs.
"""
import json,time,runpy,hashlib
from pathlib import Path
import sympy as s
path=Path(__file__).resolve().parent;tic=time.monotonic()
X,r,t,u=s.symbols('X r t u')
cn=json.loads((path/'connection.json').read_text())
certfile=path/'orbit31_certificate.json'
opfile=path/'orbit31_operator.json'
cert=json.loads(certfile.read_text());op=json.loads(opfile.read_text())
runpy.run_path(str(path/'verify_orbit31_connection.py'))
e=1+r+r*r+3*t;f=-(1+r)*(r+3*t)/2
D=s.sympify(cn['Delta']);Dp=s.Poly(D,X)
p=u**4-e*u*u-2*f*u-3*r*t
assert s.expand(p.subs(u,1))==0 and s.expand(p.subs(u,r))==0
J=(r-1)*(r-3*t+2)*(2*r*r+r-3*t)/(2*r)
jac=(s.diff(e,r)-e/(2*r))*(s.diff(f,t)-3*f/(4*t))-(s.diff(e,t)-e/(2*t))*(s.diff(f,r)-3*f/(4*r))
assert s.cancel(4*t*jac-J)==0
b1=(X+2*e+3*f+4*r*t)/(4-2*e-2*f)
br=(X*r*r+2*e*r+3*f+4*t)/(4*r**3-2*e*r-2*f)
h=s.cancel(J*b1**3*br);hn,hd=s.fraction(h);assert not hd.has(X)
hp=s.Poly(hn,X);dc=[Dp.nth(i) for i in range(5)]
R3=-(dc[1]+2*dc[2]*X+3*dc[3]*X*X)/(4*dc[4])
R4=-(dc[0]+s.Rational(3,2)*dc[1]*X+2*dc[2]*X*X+s.Rational(5,2)*dc[3]*R3)/(3*dc[4])
hr=hp.nth(0)+hp.nth(1)*X+hp.nth(2)*X*X+hp.nth(3)*R3+hp.nth(4)*R4
Sx=hp.nth(3)/(2*dc[4])+hp.nth(4)*(X/(3*dc[4])-5*dc[3]/(12*dc[4]**2))
assert s.cancel(hn-hr-s.diff(Sx,X)*D-Sx*s.diff(D,X)/2)==0
print('PASS original spectral weights, full Jacobian and X reduction',round(time.monotonic()-tic,2),flush=True)
Ge=s.sympify(json.loads((path/'poles.json').read_text())['G'])
G=s.Poly(Ge,r,t,domain=s.ZZ);Gr=G.diff(r);Gt=G.diff(t)
zero=s.Poly(0,r,t,domain=s.ZZ);one=s.Poly(1,t,domain=s.ZZ);cache={}
def up(coeff):return s.Poly.from_list(list(reversed(coeff)),t,domain=s.ZZ) if coeff else s.Poly(0,t,domain=s.ZZ)
def dp(coeff):
    key=tuple(coeff)
    if key not in cache:cache[key]=up(coeff)
    return cache[key]
def lcm_many(polys):
    result=one
    for q in set(polys):result=s.lcm(result,q)
    return result

def scalar(p):return s.Poly.from_dict({(0,k[0]):c for k,c in p.terms()},(r,t),domain=s.ZZ)
def mulscale(p,L,D):return p*scalar(L.exquo(D))
def pack_pairs(polys):
    D=lcm_many([dp(q) for poly in polys for n,q in poly if n]);out=[]
    for poly in polys:
        coefficients={}
        for j,(num,den) in enumerate(poly):
            if not num:continue
            a=up(num)*D.exquo(dp(den))
            for (k,),c in a.terms():coefficients[j,k]=c
        out.append(s.Poly.from_dict(coefficients,(r,t),domain=s.ZZ))
    return out,D

def pack_exprs(expressions):
    polys=[]
    for expr in expressions:
        pp=s.Poly(s.cancel(expr),r);row=[]
        for j in range(pp.degree()+1 if pp else 0):
            a,b=s.fraction(s.cancel(pp.nth(j)));pa,pb=s.Poly(a,t,domain=s.QQ),s.Poly(b,t,domain=s.QQ)
            den=s.ilcm(*(c.q for c in pa.all_coeffs()+pb.all_coeffs()))
            row.append([[int(den*pa.nth(k)) for k in range(pa.degree()+1)] if pa else [],
                        [int(den*pb.nth(k)) for k in range(pb.degree()+1)]])
        polys.append(row)
    return pack_pairs(polys)

def mv(v,M):return [sum((v[i]*M[i][j] for i in range(3)),zero) for j in range(3)]
myflat,Dy=pack_exprs([s.cancel(s.sympify(v)*Ge) for row in cn['connections']['r'] for v in row])
mtflat,Dt=pack_exprs([s.cancel(s.sympify(v)*Ge) for row in cn['connections']['t'] for v in row])
My=[myflat[3*i:3*i+3] for i in range(3)];Mt=[mtflat[3*i:3*i+3] for i in range(3)]
forms={item['name']:pack_pairs(item['numerator']) for item in cert['forms']}
print('loaded integer numerator / denominator forms',round(time.monotonic()-tic,2),flush=True)
Nraw,Draw=pack_exprs([s.cancel(s.Poly(hr,X).nth(i)*Ge**3/hd) for i in range(3)])
F,Df=forms['f0'];B,Db=forms['binit'];BM=mv(B,My);L=lcm_many([Draw,Df,Db,Db*Dy]);GG=G*G
for i in range(3):
    res=mulscale(Nraw[i],L,Draw)-mulscale(F[i]*GG,L,Df)-mulscale(B[i].diff(r)*G-2*B[i]*Gr,L,Db)-mulscale(BM[i],L,Db*Dy)
    assert res.is_zero,('initial',i)
print('PASS exact initial Hermite reduction',round(time.monotonic()-tic,2),flush=True)
for k in range(16):
    F,Df=forms[f'f{k}'];N,Dn=forms[f'f{k+1}'];B,Db=forms[f'b{k}']
    FM=mv(F,Mt);BM=mv(B,My);L=lcm_many([Df*Df,Df*Dt,Dn,Db,Db*Dy])
    dff=scalar(Df);dfp=scalar(Df.diff(t))
    for i in range(3):
        derivative=(F[i].diff(t)*dff-F[i]*dfp)*G-F[i]*dff*Gt
        res=mulscale(derivative,L,Df*Df)+mulscale(FM[i],L,Df*Dt)-mulscale(N[i]*G,L,Dn)
        res-=mulscale(B[i].diff(r)*G-B[i]*Gr,L,Db)+mulscale(BM[i],L,Db*Dy)
        assert res.is_zero,('derivative',k,i)
    print('PASS exact derivative / Hermite identity',k,round(time.monotonic()-tic,2),flush=True)
assert len(cert['relation'])==26 and op['order']==16
operator=list(map(up,op['coefficients']));assert operator[-1]
for k,(a,b) in enumerate(cert['relation'][:17]):
    assert operator[k]*up(b)==operator[-1]*up(a),('operator normalization',k)
terms=[]
for k,(a,b) in enumerate(cert['relation'][:17]):
    F,Df=forms[f'f{k}'];terms.append(([x*scalar(up(a)) for x in F],Df*up(b)))
index=17
for i in range(3):
    for j in range(5-2*i):
        B=[zero]*3;B[i]=s.Poly(r**j,r,t,domain=s.ZZ);BM=mv(B,My)
        E=[B[q].diff(r)*G*scalar(Dy)+BM[q] for q in range(3)]
        a,b=cert['relation'][index];index+=1
        terms.append(([x*scalar(up(a)) for x in E],Dy*up(b)))
assert index==26
L=lcm_many([d for v,d in terms])
for i in range(3):
    residual=sum((mulscale(v[i],L,d) for v,d in terms),zero)
    assert residual.is_zero,('final relation',i)
assert op['degrees']==[-1,243]+list(range(249,264))
print('PASS final exact scalar differential operator',round(time.monotonic()-tic,2),flush=True)
cert['status']='proved by all exact rational identities over Z[t,r] after clearing denominators'
op.update(status='proved order-16 ODE for the actual type-31 spectral two-form, modulo X/r exact forms',
          certificate='orbit31_certificate.json',verification='verify_orbit31.py')
(path/'orbit31_certificate.json').write_text(json.dumps(cert,indent=2)+'\n')
(path/'orbit31_operator.json').write_text(json.dumps(op,indent=2)+'\n')
report={'all_exact_checks':'PASS','order':16,'t_degree':263,'seconds':round(time.monotonic()-tic,2),
        'input_certificate_sha256':hashlib.sha256(certfile.read_bytes()).hexdigest(),
        'finite_term_testing_used_as_proof':False,'modular_reconstruction_used_as_proof':False}
(path/'verification31.json').write_text(json.dumps(report,indent=2)+'\n')
print('ALL EXACT CHECKS PASS',round(time.monotonic()-tic,2),flush=True)
