import os
HERE=os.path.dirname(os.path.abspath(__file__))
DATA=os.path.join(HERE,'..','..','certificates')
OUT=HERE
import json, time, sys; sys.set_int_max_str_digits(0)
from fractions import Fraction
from math import factorial
import sympy as sp
import cert
n=sp.symbols('n')
dp=json.load(open(os.path.join(OUT,'dp_vals.json')))
def bfile(s):
    d={}
    for l in open(os.path.join(DATA,f'b_{s}.txt')):
        l=l.strip()
        if l and not l.startswith('#'):
            i,v=l.split(); d[int(i)]=int(v)
    return d
B={s:bfile(s) for s in ('A172572','A172671')}
# 1. DP vs b-file
for s in B:
    ok=all(dp[s][i]==B[s][i] for i in range(1,len(dp[s])))
    print(s,"DP(1..%d) == b-file:"%(len(dp[s])-1),ok, "b-file range",min(B[s]),max(B[s]))
# 2. direct Gaussian moment bridge
def Qpolys(eps,N):
    Q=[[1],[0,1]]
    for m in range(1,N):
        a=[0]+Q[m]; b=Q[m-1]
        c=[a[i]+(eps*m*b[i] if i<len(b) else 0) for i in range(len(a))]
        Q.append(c)
    return Q
def polmul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y: c[i+j]+=x*y
    return c
def gauss(p):
    s=0; df=1  # E Z^{2m}=(2m-1)!!
    for i in range(0,len(p),2):
        if i>0: df*=(i-1)
        s+=p[i]*df
    return s
for eps,s in ((-1,'A172572'),(1,'A172671')):
    t=time.time(); Nb=40
    Q=Qpolys(eps,Nb)
    ok=True
    for m in range(Nb+1):
        q2=polmul(Q[m],Q[m]); q6=polmul(polmul(q2,q2),q2)
        val=Fraction(factorial(3*m)*gauss(q6),factorial(m)**6)
        if val!=dp[s][m]: ok=False; print("bridge mismatch",s,m)
    print(s,"bridge (3n)!/(n!)^6 E[Q_n^6] == DP for n=0..%d:"%Nb,ok,"%.1fs"%(time.time()-t))
    # transfer check vs direct mixed moments
    keys,T,_=cert.build_T(eps)
    Tf=sp.lambdify(n,T,'sympy')
    def V(m):
        y,z=Q[m],Q[m-1]
        out=[]
        for k in keys:
            p=[1]
            for _ in range(6-k): p=polmul(p,y)
            for _ in range(k): p=polmul(p,z)
            out.append(gauss(p))
        return sp.Matrix(out)
    ok=all(T.subs(n,m)*V(m)==V(m+1) for m in range(1,30))
    print(s,"V_{n+1}=T(n)V_n with direct moments, n=1..29:",ok)
# 3. recurrence on all known values, and extension
def rec_coeffs(s):
    p=cert.oeis_operator(os.path.join(DATA,f'{s}.txt'),s)
    out=[]
    for c in p:
        cs=[int(x) for x in sp.Poly(sp.expand(c),n).all_coeffs()]
        def f(m,cs=cs):
            v=0
            for x in cs: v=v*m+x
            return v
        out.append(f)
    return out
ext={}
for s in B:
    P=rec_coeffs(s); d=len(P)-1
    vals={0:1, **B[s]}
    bad=[m for m in range(0,max(B[s])-d+1) if sum(P[j](m)*vals[m+j] for j in range(d+1))!=0]
    print(s,"recurrence residual zero on b-file for n=0..%d (a(0)=1):"%(max(B[s])-d), not bad, bad[:5])
    # extend to N
    N=int(sys.argv[1]) if len(sys.argv)>1 else 1200
    a=[vals[i] for i in range(d)]
    t=time.time()
    for m in range(0,N-d):
        num=-sum(P[j](m)*a[m+j] for j in range(d))
        den=P[d](m)
        q,r=divmod(num,den)
        assert r==0, (s,m)
        a.append(q)
    assert all(a[i]==vals[i] for i in vals)
    ext[s]=a
    print(s,"extended by recurrence to n=%d, all integer, %.1fs"%(N,time.time()-t))
json.dump({s:[str(x) for x in ext[s]] for s in ext},open(os.path.join(OUT,'ext.json'),'w'))
# 4. bridge vs recurrence at larger n (independent exact formula): a few n up to 200
for eps,s in ((-1,'A172572'),(1,'A172671')):
    Q=Qpolys(eps,200)
    t=time.time()
    for m in (60,100,150,200):
        q2=polmul(Q[m],Q[m]); q6=polmul(polmul(q2,q2),q2)
        val=Fraction(factorial(3*m)*gauss(q6),factorial(m)**6)
        assert val==ext[s][m],(s,m)
    print(s,"Gaussian-moment value == recurrence value at n=60,100,150,200 (%.1fs)"%(time.time()-t))
