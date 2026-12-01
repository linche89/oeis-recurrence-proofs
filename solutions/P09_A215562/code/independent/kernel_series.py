# independent check: excursion GF E(a,b,c,d) (truncated) satisfies the claimed algebraic equations
from collections import defaultdict
L=22
def mul(P,Q):
    R=defaultdict(int)
    for e1,c1 in P.items():
        s1=sum(e1)
        for e2,c2 in Q.items():
            if s1+sum(e2)<=L:
                R[tuple(x+y for x,y in zip(e1,e2))]+=c1*c2
    return {e:c for e,c in R.items() if c}
def add(*Ps):
    R=defaultdict(int)
    for P in Ps:
        for e,c in P.items(): R[e]+=c
    return {e:c for e,c in R.items() if c}
def sc(k,P): return {e:k*c for e,c in P.items()}
ONE={(0,0,0,0):1}
def var(i): e=[0]*4; e[i]=1; return {tuple(e):1}
a,b,c,d=[var(i) for i in range(4)]
def excursions(steps):  # steps: list of (height change, var index)
    E=defaultdict(int); E[(0,0,0,0)]=1
    layer={0:{(0,0,0,0):1}}
    for m in range(L):
        new=defaultdict(lambda: defaultdict(int))
        for h,P in layer.items():
            for dh,vi in steps:
                if h+dh<0: continue
                for e,cf in P.items():
                    e2=list(e); e2[vi]+=1; new[h+dh][tuple(e2)]+=cf
        layer={h:dict(P) for h,P in new.items()}
        for e,cf in layer.get(0,{}).items(): E[e]+=cf
    return dict(E)
def pw(P,k):
    R=ONE
    for _ in range(k): R=mul(R,P)
    return R
# #8: steps +2(a) +1(b) -1(c) -2(d)
E=excursions([(2,0),(1,1),(-1,2),(-2,3)])
X=mul(a,d); Y=mul(b,c); H=add(mul(a,mul(c,c)),mul(d,mul(b,b)))
E2=mul(E,E); XE2=mul(X,E2)
lhs=add(mul(add(ONE,sc(-1,E),XE2), pw(add(ONE,sc(-1,XE2)),2)), mul(mul(Y,E2),add(ONE,XE2)), mul(H,mul(E2,E)))
print('#8 eq (1) residual terms up to degree',L,':',len(lhs), ' #E terms',len(E))
# #9: steps +1(a) +3(b) -1(c) -3(d)
E=excursions([(1,0),(3,1),(-1,2),(-3,3)])
X=mul(a,c); Y=mul(b,d); H=add(mul(pw(a,3),d),mul(b,pw(c,3)))
E2=mul(E,E); x=mul(X,E2); q=mul(Y,E2); h=mul(H,mul(E2,E2))
one_q=add(ONE,q); t=add(ONE,pw(q,3),sc(-1,mul(q,E)))
term1=mul(add(ONE,q,sc(-1,E)),pw(t,3))
term2=mul(mul(pw(one_q,2),x),mul(t,add(pw(q,3),sc(-3,pw(q,2)),sc(-3,q),ONE,sc(2,mul(q,E)))))
term3=mul(pw(one_q,4),add(mul(q,mul(x,x)),mul(pw(add(ONE,sc(-1,q)),2),h)))
res=add(term1,term2,term3)
print('#9 eq (5) residual terms up to degree',L,':',len(res), ' #E terms',len(E))
