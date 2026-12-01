import os
HERE=os.path.dirname(os.path.abspath(__file__))
DATA=os.path.join(HERE,'..','..','certificates')
OUT=HERE
# Independent re-derivation of the moment closure + certificate of the OEIS operator over Q(n).
import re, sys, time, sympy as sp
from functools import lru_cache
n=sp.symbols('n')
def oeis_operator(fname, sid):
    txt=open(fname).read()
    lines=[l for l in txt.splitlines() if l.startswith('%F '+sid) and 'Conjectured recurrence' in l]
    s=lines[0].split(':',1)[1].split('= 0')[0]
    s=s.replace('^','**')
    # split into terms by a(n + j) / a(n)
    expr=sp.sympify(s.replace('a(n + ','A(').replace('a(n)','A(0)'), locals={'A':sp.Function('A'),'n':n})
    A=sp.Function('A')
    coeffs={}
    expr=sp.expand(expr)
    for j in range(6):
        c=expr.coeff(A(j))
        if c!=0: coeffs[j]=sp.factor(c)
    # sanity: reconstruct
    assert sp.expand(sum(coeffs[j]*A(j) for j in coeffs)-expr)==0
    return [coeffs[j] for j in range(max(coeffs)+1)]

def build_T(eps):
    @lru_cache(maxsize=None)
    def M(r,k):
        # returns dict basis-> coefficient (rational fn of n); basis = I_k for even k (minus: I_2,I_4,I_6)
        if (r+k)%2: return {}
        if r==0:
            if eps==-1 and k==0:
                return {2:5*n}       # I_0 = 5 n I_2  (from IBP at r=0,k=1)
            return {k:sp.Integer(1)}
        if eps==-1 and k==1:
            # my derivation: M_{r,1}(4n+r+1) = r M_{r-1,0} + 5 n r M_{r-1,2} + 20 n^2 M_{r,3}
            return comb([(r/(4*n+r+1),M(r-1,0)),(5*n*r/(4*n+r+1),M(r-1,2)),(20*n**2/(4*n+r+1),M(r,3))])
        # IBP: (1+eps k) M_{r,k} = (r-1) M_{r-2,k} + (6-k) n M_{r-1,k+1} + eps k M_{r-1,k-1}
        c=sp.Integer(1+eps*k)
        terms=[]
        if r>=2: terms.append(((r-1)/c, M(r-2,k)))
        if k<6: terms.append(((6-k)*n/c, M(r-1,k+1)))
        if k>0: terms.append((eps*k/c, M(r-1,k-1)))
        return comb(terms)
    def comb(terms):
        out={}
        for c,d in terms:
            for b,v in d.items():
                out[b]=out.get(b,0)+c*v
        return {b:sp.cancel(v) for b,v in out.items() if sp.cancel(v)!=0}
    keys=[2,4,6] if eps==-1 else [0,2,4,6]
    rows=[]
    for k in keys:
        acc={}
        for j in range(0,7-k):
            for b,v in M(6-k-j,j).items():
                acc[b]=acc.get(b,0)+sp.binomial(6-k,j)*(eps*n)**j*v
        rows.append([sp.factor(sp.cancel(acc.get(b,0))) for b in keys])
    return keys, sp.Matrix(rows), M

def check(eps, sid, fname):
    t=time.time()
    keys,T,M=build_T(eps)
    print("eps",eps,"T=",T)
    # extra: verify the IBP relation k=1 (constraint) at higher r is consistent (the minus case has an overdetermined system)
    p=oeis_operator(fname,sid); d=len(p)-1
    print(sid,"order",d,"degrees",[sp.degree(sp.expand(c),n) for c in p])
    ell = (lambda m: sp.Matrix([[5*m,0,0]])) if eps==-1 else (lambda m: sp.Matrix([[1,0,0,0]]))
    total=sp.zeros(1,len(keys)); B=sp.eye(len(keys))
    for j in range(d+1):
        g=sp.Mul(*[3*n+u for u in range(1,3*j+1)])/sp.Mul(*[(n+u)**6 for u in range(1,j+1)])
        total+= p[j]*g*ell(n+j)*B
        B=T.subs(n,n+j)*B
    total=total.applyfunc(sp.cancel)
    print(sid,"certificate entries:",list(total),"time %.1fs"%(time.time()-t))
    return T,M,keys,p
if __name__=="__main__":
    Tm=check(-1,"A172572",os.path.join(DATA,'A172572.txt'))
    Tp=check(+1,"A172671",os.path.join(DATA,'A172671.txt'))
