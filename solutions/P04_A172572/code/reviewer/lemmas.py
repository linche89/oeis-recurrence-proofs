import os
HERE=os.path.dirname(os.path.abspath(__file__))
DATA=os.path.join(HERE,'..','..','certificates')
OUT=HERE
import random, itertools
from math import factorial, prod
from fractions import Fraction
E=list(itertools.combinations(range(6),2))
def M(k): return factorial(sum(k))//prod(factorial(x) for x in k)
def vp(x,p):
    if x==0: return 10**9
    v=0
    while x%p==0: x//=p; v+=1
    return v
def vpq(fr,p):
    fr=Fraction(fr); return vp(fr.numerator,p)-vp(fr.denominator,p)
def U(m,p): return prod(j for j in range(1,m+1) if j%p)
# lemma (5)/(6) on random vectors
random.seed(1); bad=0; cnt=0
for _ in range(20000):
    p=random.choice([2,3,5,7])
    b=[random.choice([0,0,1,2,3,4,5,6,8,9,10,12,16,18,25,27]) for _ in range(15)]
    if sum(b)==0: continue
    s=min(vp(x,p) for x in b if x)
    R=Fraction(M([p*x for x in b]),M(b)); cnt+=1
    assert R==Fraction(U(p*sum(b),p),prod(U(p*x,p) for x in b))
    if p**(s+1)>2:
        if vpq(R-1,p)<2*s+2: bad+=1; print("lemma5 fail",p,b)
    else:
        c1=sum(b)//2-sum(x//2 for x in b)
        if (R-(-1)**c1)%4 if False else vpq(R-(-1)**c1,2)<2: bad+=1; print("lemma6 fail",b)
print("lemma (4)-(6) random tests:",cnt,"bad",bad)
# enumerate all edge-multiplicity vectors with all degrees N
def vectors(N):
    out=[]
    deg=[0]*6; k=[0]*15
    def rec(i):
        if i==15:
            if all(d==N for d in deg): out.append(tuple(k))
            return
        u,v=E[i]
        # vertex u's last edge index: force completion
        hi=min(N-deg[u],N-deg[v])
        lo=0
        last_u=max(j for j,e in enumerate(E) if u in e)
        if last_u==i: lo=N-deg[u]
        if lo>hi: return
        for x in range(lo,hi+1):
            k[i]=x; deg[u]+=x; deg[v]+=x
            rec(i+1)
            deg[u]-=x; deg[v]-=x
        k[i]=0
    rec(0); return out
for N in range(1,9):
    V=vectors(N); tot=sum(M(k) for k in V)
    print("N",N,"#vectors",len(V),"sum M =",tot)
    for p in (2,3,5,7):
        t=vp(N,p)
        if t==0: continue
        for k in V:
            s=min(vp(x,p) for x in k if x)
            assert vp(M(k),p)>=2*max(t-s,0),(N,p,k)
        # termwise congruence with r=t... for every r<=t: N=n p^r
        for r in range(1,t+1):
            Vb=set(vectors(N//p))
            for k in V:
                if all(x%p==0 for x in k):
                    b=tuple(x//p for x in k); assert b in Vb
                    assert vp(M(k)-M(b),p)>=2*r,(N,p,r,k)
                else: assert vp(M(k),p)>=2*r
            assert len([k for k in V if all(x%p==0 for x in k)])==len(Vb)
        print("   p=%d t=%d: (3) and termwise congruences OK"%(p,t))
