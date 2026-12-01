import os
HERE=os.path.dirname(os.path.abspath(__file__))
DATA=os.path.join(HERE,'..','..','certificates')
OUT=HERE
import json, sys, time; sys.set_int_max_str_digits(0)
from sympy import primerange
E=json.load(open(os.path.join(OUT,'ext.json')))
for s in ('A172572','A172671'):
    a=[int(x) for x in E[s]]; N=len(a)-1
    t=time.time()
    c1=[p for p in primerange(2,N+1) if (a[p]-90)%(p*p)]
    tests=0; fails=[]; sharp=0
    for p in primerange(2,N+1):
        pr=p
        r=1
        while pr<=N:
            for m in range(1,N//pr+1):
                tests+=1
                d=a[m*pr]-a[m*pr//p]
                if d%(p**(2*r)): fails.append((m,p,r))
                elif d%(p**(2*r+1)): sharp+=1
            r+=1; pr*=p
    print(s,"N=%d: a(p)==90 mod p^2 fails for primes:"%N, c1[:10], "(#primes tested %d)"%len(list(primerange(2,N+1))))
    print(s,"  a(n p^r)==a(n p^(r-1)) mod p^(2r): tests=%d fails=%d first=%s ; cases where NOT also mod p^(2r+1): %d   %.1fs"%(tests,len(fails),fails[:8],sharp,time.time()-t))
