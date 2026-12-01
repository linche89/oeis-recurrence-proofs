# Usage: python spantest.py <p: 1000000007|65521> <N> [perturb_index]
# Test: a(n) mod p (n=1..N) lies in the direct sum of solution spaces of the five component recurrences.
import json, sys, sympy as s, numpy as np, time
from pathlib import Path
CERT=Path(__file__).resolve().parent.parent.parent/'certificates'
base=str(CERT/'research/continuation_10_14'); p=int(sys.argv[1]); N=int(sys.argv[2])
termfile=str(CERT/'research/continuation_10_14/combinatorics10'/('terms_mod_1000000007.txt' if p==10**9+7 else 'terms_mod_65521_extended.txt'))
PERTURB=int(sys.argv[3]) if len(sys.argv)>3 else None  # optional control: add 1 to a(PERTURB)
files=['recurrence10/orbit4_recurrence_order5.json','spectral22/orbit22_recurrence_order12.json','spectral31/orbit31_recurrence_order253.json','combinatorics10/orbit211_recurrence_order145.json']
nn=s.symbols('n')
recs=[]
for f in files:
    d=json.load(open(base+'/'+f)); c=d['coefficients']
    lf=s.sympify(d['leading_factorization'].replace('^','**'),locals={'n':nn})
    asc=sum(v*nn**k for k,v in enumerate(c[-1]))
    assert s.expand(asc-lf)==0, f   # confirm ascending-power convention via stated factorization
    recs.append((f,c))
recs.append(('1111',[[3],[1]]))
a={int(x):int(y) for x,y in (l.split() for l in open(termfile))}
t0=time.time()
basis=[]
def ev(poly,n): 
    r=0
    for co in reversed(poly): r=(r*n+co)%p
    return r
for f,c in recs:
    r=len(c)-1
    # solution sequences s[k][n], n=1..N ; basis k: initial s(1..r)=e_k
    S=np.zeros((r,N+1),dtype=object)
    for k in range(r): S[k,1+k]=1
    for n in range(1,N-r+1):
        cs=[ev(c[j],n) for j in range(r+1)]
        lc=cs[r]; assert lc!=0, (f,n,'leading coeff zero mod p')
        inv=pow(lc,-1,p)
        acc=np.zeros(r,dtype=object)
        for j in range(r):
            if cs[j]: acc=acc+cs[j]*S[:,n+j]
        S[:,n+r]=(-acc*inv)%p
    basis.extend(list(S[:,1:]))
    print(f,'order',r,'basis built',round(time.time()-t0,1),flush=True)
M=np.array([[int(v) for v in row] for row in basis],dtype=np.int64).T  # N x 416
rhs=np.array([a[n]%p for n in range(1,N+1)],dtype=np.int64)
if PERTURB: rhs[PERTURB-1]=(rhs[PERTURB-1]+1)%p; print("perturbed a(%d)"%PERTURB)
Aug=np.concatenate([M,rhs[:,None]],axis=1)
rows,cols=Aug.shape; rnk=0; piv=[]
for col in range(cols-1):
    pr=None
    for i in range(rnk,rows):
        if Aug[i,col]%p: pr=i;break
    if pr is None: continue
    Aug[[rnk,pr]]=Aug[[pr,rnk]]
    inv=pow(int(Aug[rnk,col]),-1,p); Aug[rnk]=(Aug[rnk]*inv)%p
    f=Aug[:,col].copy(); f[rnk]=0
    nz=np.nonzero(f)[0]
    for i in nz:
        Aug[i]=(Aug[i]-(int(f[i])*Aug[rnk])%p)%p
    rnk+=1
inconsistent=[i for i in range(rnk,rows) if Aug[i,-1]%p]
print('rows',rows,'rank of component basis',rnk,'inconsistent rows',len(inconsistent),'time',round(time.time()-t0,1))
