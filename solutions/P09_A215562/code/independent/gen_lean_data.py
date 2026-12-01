"""Regenerates the data part of lean/P09_A215562/Data.lean (written to data9_body.lean; the
file header (imports, ofZ1/ofZ2, namespace) is kept by hand). Run from this folder (~80 s)."""
import json, sympy as sp, time
n,l,A_=sp.symbols('n l A_')
C='../../certificates/'
def U(al,m,L):
    g=sp.gamma
    return (g(m+1)**4/g(4*m+1)*2**(2*L+3)*g(4*m+1)/(g(L+1)*g(4*m-L+1))*(4*m-3-3*L)/(2*m-1-L)**2
            *(g(2*m-L)/(g(m-L)*g(m+1)))**2*g(2*m+A_+1)/(g(L+3)*g(2*m+A_-L-1)))
def P(e): return sp.Poly(sp.expand(e),n,l)
def intpoly(e):
    p=P(e); 
    for c in p.coeffs(): assert sp.Rational(c).q==1, c
    return p
def z2(p):  # list over l ascending of list over n ascending of ints
    p=sp.Poly(p.as_expr(),n,l)
    dl=p.degree(l) if not p.is_zero else -1
    out=[]
    for b in range(dl+1):
        col=[0]*(max(p.degree(n),0)+1)
        for (a,bb),c in zip(p.monoms(),p.coeffs()):
            if bb==b: col[a]=int(c)
        while col and col[-1]==0: col.pop()
        out.append(col)
    return out
def z1(e):
    p=sp.Poly(sp.expand(e),n); cs=[int(c) for c in reversed(p.all_coeffs())]
    for c in p.all_coeffs(): assert sp.Rational(c).q==1
    return cs
def lean2(name,lst,doc):
    s='[' + ',\n  '.join('['+', '.join(map(str,col))+']' for col in lst) + ']'
    return f'/-- {doc} -/\ndef {name} : P2 := ofZ2 {s}\n\n'
def lean1(name,lst,doc):
    return f'/-- {doc} -/\ndef {name} : P1 := ofZ1 [{", ".join(map(str,lst))}]\n\n'
out=[]
for label,alv in (('zero',0),('half',sp.Rational(1,2))):
    t0=time.time()
    d=json.load(open(C+f'certificate_{label}.json')); r=d['order']
    Pj=[sp.sympify(v,locals={'n':n}) for v in json.load(open(C+f'exact_{label}_operator.json'))['polynomials']]
    sc=256 if label=='half' else 1
    X=sc*sum(sp.sympify(c,locals={'n':n})*l**k for k,c in enumerate(d['X_coefficients']))
    Nn=sc*sp.sympify(d['H_numerator'],locals={'n':n,'l':l}); Dd=sc*sp.sympify(d['H_denominator'],locals={'n':n,'l':l})
    Aa=sp.sympify(d['A'],locals={'n':n,'l':l}); Bb=sp.sympify(d['B'],locals={'n':n,'l':l})
    V=U(A_,n+r,l)/(4*(n+r)-3-3*l)
    cj=[sp.factor(sp.combsimp(U(A_,n+j,l)/V)).subs(A_,alv) for j in range(r+1)]
    rho=sp.factor(sp.combsimp(V.subs(l,l+1)/V)).subs(A_,alv)
    nums=[];dens=[]
    for c in cj:
        a,b=sp.fraction(sp.factor(c)); 
        # make integral
        k=sp.lcm([sp.Rational(x).q for x in sp.Poly(sp.expand(a),n,l).coeffs()]+[sp.Rational(x).q for x in sp.Poly(sp.expand(b),n,l).coeffs()])
        nums.append(sp.factor(a*k)); dens.append(sp.factor(b*k))
    G=sp.Integer(1)
    for b in dens: G=sp.lcm(G,sp.expand(b))
    Gq=[sp.factor(sp.cancel(G/b)) for b in dens]
    rn,rd=sp.fraction(sp.factor(rho)); k=sp.lcm([sp.Rational(x).q for x in sp.Poly(sp.expand(rn),n,l).coeffs()]+[sp.Rational(x).q for x in sp.Poly(sp.expand(rd),n,l).coeffs()]); rn,rd=sp.factor(rn*k),sp.factor(rd*k)
    # sanity in sympy
    e20=sp.expand(Dd*sum(Pj[j]*nums[j]*Gq[j] for j in range(r+1)) - Nn*G)
    e21=sp.expand(rn*Dd*Bb.subs(l,l+1)-rd*Dd.subs(l,l+1)*Aa)
    e22=sp.expand(Aa*X.subs(l,l+1)-Bb*X-Nn)
    print(label,'sympy checks',e20==0,e21==0,e22==0,'%.1fs'%(time.time()-t0),flush=True)
    s=f'/-! ## Component `{label}` (alpha = {alv}), order {r} -/\n\nnamespace {label.capitalize()}\n\n'
    for j in range(r+1): s+=lean1(f'op{j}',z1(Pj[j]),f'Coefficient p_{j}(n) of the proved component operator.')
    s+=lean2('A',z2(intpoly(Aa)),f'Certificate polynomial A(n,l) = {sp.factor(Aa)}.')
    s+=lean2('B',z2(intpoly(Bb)),f'Certificate polynomial B(n,l) = {sp.factor(Bb)}.')
    s+=lean2('D',z2(intpoly(Dd)),f'Certificate denominator D(n,l) (scaled by {sc}) = {sp.factor(Dd)}.')
    s+=lean2('X',z2(intpoly(X)),f'Gosper certificate X(n,l) (scaled by {sc}).')
    s+=lean2('N',z2(intpoly(Nn)),f'Numerator N(n,l) (scaled by {sc}).')
    s+=lean2('rhoNum',z2(intpoly(rn)),f'Numerator of rho(n+r,l) = V(n+r,l+1)/V(n+r,l): {rn}.')
    s+=lean2('rhoDen',z2(intpoly(rd)),f'Denominator of rho(n+r,l): {rd}.')
    for j in range(r+1):
        s+=lean2(f'cNum{j}',z2(intpoly(nums[j])),f'Numerator of U(n+{j},l)/V(n+{r},l): {nums[j]}.')
        s+=lean2(f'cDen{j}',z2(intpoly(dens[j])),f'Denominator of U(n+{j},l)/V(n+{r},l): {dens[j]}.')
        s+=lean2(f'cMul{j}',z2(intpoly(Gq[j])),f'Cofactor G/cDen{j} for the common denominator G: {Gq[j]}.')
    s+=lean2('G',z2(intpoly(sp.expand(G))),f'Common denominator G(n,l) = {sp.factor(G)}.')
    s+=f'end {label.capitalize()}\n\n'
    out.append(s)
# Ore + raw
o=json.load(open(C+'order7_operator.json'))
s='/-! ## Order-seven operator and Ore certificate -/\n\nnamespace Ore\n\n'
for j,v in enumerate(o['polynomials']): s+=lean1(f'L{j}',z1(sp.sympify(v,locals={'n':n})),f'Coefficient L_{j}(n) of the order-7 operator for u_n.')
for j,v in enumerate(o['left_multipliers_zero']): s+=lean1(f'Az{j}',z1(sp.sympify(v,locals={'n':n})),f'Left multiplier coefficient A_{j}(n) (zero component).')
for j,v in enumerate(o['left_multipliers_half']): s+=lean1(f'Bh{j}',z1(sp.sympify(v,locals={'n':n})),f'Left multiplier coefficient B_{j}(n) (half component).')
s+=lean1('Cd',z1(sp.sympify(o['common_divisor'],locals={'n':n})),'Common left factor C(n), degree 61.')
s+='end Ore\n\n'
raw=json.load(open(C+'order7_raw_operator.json'))
s+='namespace Raw\n\n'
for j,v in enumerate(raw['polynomials']): s+=lean1(f'r{j}',z1(sp.sympify(v,locals={'n':n})),f'Coefficient r_{j}(n) of the raw order-7 recurrence for a(n).')
M=sp.sympify(raw['normalization_multiplier'],locals={'n':n}); Mn,Md=sp.fraction(sp.together(M))
s+=lean1('Mnum',z1(Mn),f'Numerator of the normalisation multiplier M(n) = {Mn}.')
s+=lean1('Mden',z1(Md),f'Denominator of M(n) = {Md}.')
s+='end Raw\n\n'
out.append(s)
open('data9_body.lean','w',encoding='utf-8').write(''.join(out))
