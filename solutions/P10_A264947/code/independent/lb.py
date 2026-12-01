# Independent check: the 1406x1406 matrices M[n,(j,k)] = n^k a(n+j) mod 65521, n=1..1406, have full rank.
import numpy as np, sys, time
p=65521
from pathlib import Path
t={int(a):int(b) for a,b in (l.split() for l in open(Path(__file__).resolve().parent.parent.parent/'certificates/research/continuation_10_14/combinatorics10/terms_mod_65521_extended.txt'))}
def rank(r,d):
    N=(r+1)*(d+1)
    M=np.zeros((N,N),dtype=np.int64)
    for i,n in enumerate(range(1,N+1)):
        pw=[pow(n,k,p) for k in range(d+1)]
        for j in range(r+1):
            for k in range(d+1): M[i,j*(d+1)+k]=pw[k]*t[n+j]%p
    rk=0
    for c in range(N):
        nz=np.nonzero(M[rk:,c])[0]
        if len(nz)==0: continue
        pr=rk+nz[0]; M[[rk,pr]]=M[[pr,rk]]
        M[rk]=M[rk]*pow(int(M[rk,c]),-1,p)%p
        f=M[:,c].copy(); f[rk]=0
        M-= (f[:,None]*M[rk][None,:])%p; M%=p
        rk+=1
    return N,rk
for r,d in [(36,37),(37,36)]:
    t0=time.time(); print(r,d,rank(r,d),round(time.time()-t0,1),flush=True)
