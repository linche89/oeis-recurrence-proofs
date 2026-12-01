#!/usr/bin/env python3
"""Exact fraction-free verification over Z[t,z] of the 211 component.

No modular reconstruction or finite term comparison is trusted here.
Every connection, reduction, derivative and final relation is replayed.
"""
import sympy as s,json,time,runpy
from pathlib import Path
path=Path(__file__).resolve().parent;tic=time.monotonic()
X,z,r,t,u=s.symbols('X z r t u')
setup=json.loads((path/'orbit211_setup.json').read_text())
cn=json.loads((path/'orbit211_connection_fast.json').read_text())
cert=json.loads((path/'orbit211_certificate.json').read_text())
op=json.loads((path/'orbit211_operator.json').read_text())
runpy.run_path(str(path/'verify_orbit211_connection.py'))
e=1+r+r*r+3*z/r;f=-(1+r)*(r+3*z/r)/2
Delta=s.discriminant(u**4-X*u**3+e*u*u-f*u+z,u)
D=s.sympify(setup['Dtilde']);assert s.cancel(D-16*r**6*Delta)==0
ps=u**4-e*u*u-2*f*u-3*z
b1=(X+2*e+3*f+4*z)/(4-2*e-2*f)
br=(X*r*r+2*e*r+3*f+4*z/r)/(4*r**3-2*e*r-2*f)
J=(2*e-4*z*s.diff(e,z))*s.diff(f,r)-(3*f-4*z*s.diff(f,z))*s.diff(e,r)
assert s.cancel(J-s.sympify(setup['jacobian_J']))==0
h=s.sympify(setup['h_Dtilde_basis'])
assert s.cancel(h-4*r**3*r/z*J*Delta*b1/(s.discriminant(ps,u)*br))==0
Dp=s.Poly(D,X);dc=[Dp.nth(i) for i in range(5)]
R3=-(dc[1]+2*dc[2]*X+3*dc[3]*X*X)/(4*dc[4])
R4=-(dc[0]+s.Rational(3,2)*dc[1]*X+2*dc[2]*X*X+s.Rational(5,2)*dc[3]*R3)/(3*dc[4])
hp=s.Poly(h,X);hr=hp.nth(0)+hp.nth(1)*X+hp.nth(2)*X*X+hp.nth(3)*R3+hp.nth(4)*R4
Sx=hp.nth(3)/(2*dc[4])+hp.nth(4)*(X/(3*dc[4])-5*dc[3]/(12*dc[4]**2))
assert s.cancel(h-hr-s.diff(Sx,X)*D-Sx*s.diff(D,X)/2)==0
print('PASS full spectral amplitude, Jacobian and X-reduction primitive',round(time.monotonic()-tic,2),flush=True)

qs=[z,z-r*r,9*z-r*r,3*z-r*r-2*r,3*z-2*r**3-r*r,
    12*z+r*(r+1)**2,(r-3)**2*z-r*r*(r+1)**2,(3*r-1)**2*z-r*r*(r+1)**2]
Gr=s.expand((r-1)*s.prod(qs));Ge=s.expand(Gr.subs(r,-3*t))
G=s.Poly(Ge,z,t,domain=s.ZZ);Gz=G.diff(z);Gt=G.diff(t)
zero=s.Poly(0,z,t,domain=s.ZZ);one=s.Poly(1,t,domain=s.ZZ)
cache={}
def up(coeff):return s.Poly.from_list(list(reversed(coeff)),t,domain=s.ZZ) if coeff else s.Poly(0,t,domain=s.ZZ)
def dp(coeff):
    key=tuple(coeff)
    if key not in cache:cache[key]=up(coeff)
    return cache[key]
def lcm_many(polys):
    result=one
    for p in set(polys):result=s.lcm(result,p)
    return result
def scalar(p):return s.Poly.from_dict({(0,k[0]):c for k,c in p.terms()},(z,t),domain=s.ZZ)
def mulscale(p,L,D):return p*scalar(L.exquo(D))
def pack_pairs(polys):
    D=lcm_many([dp(q) for poly in polys for n,q in poly if n])
    out=[]
    for poly in polys:
        coefficients={}
        for j,(num,den) in enumerate(poly):
            if not num:continue
            a=up(num)*D.exquo(dp(den))
            for (k,),c in a.terms():coefficients[j,k]=c
        out.append(s.Poly.from_dict(coefficients,(z,t),domain=s.ZZ))
    return out,D
def pack_exprs(expressions):
    polys=[]
    for expr in expressions:
        p=s.Poly(s.cancel(expr),z);row=[]
        for j in range(p.degree()+1):
            a,b=s.fraction(s.cancel(p.nth(j)));pa,pb=s.Poly(a,t,domain=s.QQ),s.Poly(b,t,domain=s.QQ)
            den=s.ilcm(*(c.q for c in pa.all_coeffs()+pb.all_coeffs()))
            row.append([[int(den*pa.nth(k)) for k in range(pa.degree()+1)] if pa else [],
                        [int(den*pb.nth(k)) for k in range(pb.degree()+1)]])
        polys.append(row)
    return pack_pairs(polys)
def mv(v,M):return [sum((v[i]*M[i][j] for i in range(3)),zero) for j in range(3)]
myexpr=[s.cancel(s.sympify(v)*Gr).subs(r,-3*t) for row in cn['connections']['z'] for v in row]
mtexpr=[s.cancel(-3*s.sympify(v)*Gr).subs(r,-3*t) for row in cn['connections']['r'] for v in row]
myflat,Dy=pack_exprs(myexpr);mtflat,Dt=pack_exprs(mtexpr)
My=[myflat[3*i:3*i+3] for i in range(3)];Mt=[mtflat[3*i:3*i+3] for i in range(3)]
forms={item['name']:pack_pairs(item['numerator']) for item in cert['forms']}
print('loaded all integer numerator / scalar denominator forms',round(time.monotonic()-tic,2),flush=True)
Nraw,Draw=pack_exprs([s.cancel(s.expand(hr).coeff(X,i)*Gr**3).subs(r,-3*t) for i in range(3)])
F,Df=forms['f0'];B,Db=forms['binit'];BM=mv(B,My)
L=lcm_many([Draw,Df,Db,Db*Dy]);GG=G*G
for i in range(3):
    res=mulscale(Nraw[i],L,Draw)-mulscale(F[i]*GG,L,Df)-mulscale(B[i].diff(z)*G-2*B[i]*Gz,L,Db)-mulscale(BM[i],L,Db*Dy)
    assert res.is_zero,('initial',i)
print('PASS exact initial Hermite reduction',round(time.monotonic()-tic,2),flush=True)
for k in range(9):
    F,Df=forms[f'f{k}'];N,Dn=forms[f'f{k+1}'];B,Db=forms[f'b{k}']
    FM=mv(F,Mt);BM=mv(B,My);L=lcm_many([Df*Df,Df*Dt,Dn,Db,Db*Dy])
    dff=scalar(Df);dfp=scalar(Df.diff(t))
    for i in range(3):
        derivative=(F[i].diff(t)*dff-F[i]*dfp)*G-F[i]*dff*Gt
        res=mulscale(derivative,L,Df*Df)+mulscale(FM[i],L,Df*Dt)-mulscale(N[i]*G,L,Dn)
        res-=mulscale(B[i].diff(z)*G-B[i]*Gz,L,Db)+mulscale(BM[i],L,Db*Dy)
        assert res.is_zero,('derivative',k,i)
    print('PASS exact derivative and Hermite identity',k,round(time.monotonic()-tic,2),flush=True)
assert len(cert['relation'])==16 and op['order']==9
operator=list(map(up,op['coefficients']));assert operator[-1]
for k,(a,b) in enumerate(cert['relation'][:10]):
    assert operator[k]*up(b)==operator[-1]*up(a),('operator normalization',k)
terms=[]
for k,(a,b) in enumerate(cert['relation'][:10]):
    F,Df=forms[f'f{k}'];terms.append(([x*scalar(up(a)) for x in F],Df*up(b)))
index=10
for i in range(3):
    for j in range(3-i):
        B=[zero]*3;B[i]=s.Poly(z**j,z,t,domain=s.ZZ);BM=mv(B,My)
        E=[B[q].diff(z)*G*scalar(Dy)+BM[q] for q in range(3)]
        a,b=cert['relation'][index];index+=1
        terms.append(([x*scalar(up(a)) for x in E],Dy*up(b)))
L=lcm_many([d for v,d in terms])
for i in range(3):
    res=sum((mulscale(v[i],L,d) for v,d in terms),zero)
    assert res.is_zero,('final relation',i)
assert op['degrees']==[138,139,144,145,146,147,148,149,150,151]
print('PASS final exact scalar differential operator',round(time.monotonic()-tic,2),flush=True)
# Formal-package replay reads only frozen proof inputs and leaves them unchanged.
print('ALL EXACT CHECKS PASS: component order9, t-degree151',round(time.monotonic()-tic,2),flush=True)
