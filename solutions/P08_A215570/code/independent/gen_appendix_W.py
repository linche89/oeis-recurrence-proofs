"""Writes paper/appendix_W.tex (the certificate polynomials W_0, W_1/2) from certificates/certificate_polynomials.json.
Run from the problem folder."""
import json, sympy as sp
n,j=sp.symbols('n j')
BS=chr(92)
d=json.load(open('certificates/certificate_polynomials.json'))
def terms(poly):
    P=sp.Poly(poly,n)
    out=[]
    for (e,),c in zip(P.monoms(),P.coeffs()):
        mon='' if e==0 else ('n' if e==1 else 'n^{%d}'%e)
        out.append((int(c),mon))
    return out
def fmt(poly,per=4):
    ts=terms(poly); lines=[]; cur=''
    for i,(c,mon) in enumerate(ts):
        s=('-' if c<0 else ('+' if i>0 else ''))+str(abs(c))+mon
        cur+=s
        if (i+1)%per==0 and i+1<len(ts): lines.append(cur); cur=''
    lines.append(cur)
    return lines
out=[]
for k,name in (('W0','W_0'),('Whalf','W_{1/2}')):
    W=sum(c*j**a*n**b for a,b,c in d[k])
    P=sp.Poly(W,j)
    out.append(BS+'noindent $%s(n,j)=%ssum_r w_r(n)%s,j^r$ with'%(name,BS,BS))
    out.append(BS+'begin{align*}')
    rows=[]
    for (r,),cf in sorted(zip(P.monoms(),P.coeffs()),reverse=True):
        ls=fmt(cf)
        rows.append('w_{%d}&=%s'%(r,ls[0])+''.join((BS*2+'\n&'+BS+'quad '+x) for x in ls[1:]))
    out.append((BS*2+'\n').join(rows))
    out.append(BS+'end{align*}')
open('paper/appendix_W.tex','w').write('\n'.join(out)+'\n')
