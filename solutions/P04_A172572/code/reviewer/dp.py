import os
HERE=os.path.dirname(os.path.abspath(__file__))
DATA=os.path.join(HERE,'..','..','certificates')
OUT=HERE
# Independent DP from the definition: count ordered sequences of 3N rows (row = allowed 0/1 or 0..2 vector of sum 2)
# with column sums N. f(deficit) symmetric in columns -> memo on sorted tuple.
import sys, time, json
from functools import lru_cache
sys.setrecursionlimit(100000)
def make(allow2):
    @lru_cache(maxsize=None)
    def f(d):
        if d[0]==0: return 1   # sorted descending; all zero
        tot=0
        L=list(d)
        for i in range(6):
            if L[i]==0: break
            for j in range(i+1,6):
                if L[j]==0: break
                M=L[:]; M[i]-=1; M[j]-=1
                tot+=f(tuple(sorted(M,reverse=True)))
            if allow2 and L[i]>=2:
                M=L[:]; M[i]-=2
                tot+=f(tuple(sorted(M,reverse=True)))
        return tot
    return f
N=int(sys.argv[1])
res={}
for name,allow in (("A172572",False),("A172671",True)):
    t=time.time(); f=make(allow)
    vals=[f((n,)*6) for n in range(N+1)]
    res[name]=vals
    print(name, "N=",N, "time %.1fs"%(time.time()-t), vals[:4])
json.dump(res,open(os.path.join(OUT,'dp_vals.json'),"w"))
