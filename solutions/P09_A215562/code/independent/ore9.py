import json, sympy as sp, time
n=sp.symbols('n'); D='../../certificates/'
t0=time.time()
def rd(f,k): return [sp.Poly(sp.sympify(v,locals={'n':n}),n,domain='QQ') for v in json.load(open(D+f))[k]]
P=rd('exact_zero_operator.json','polynomials'); Q=rd('exact_half_operator.json','polynomials')
o=json.load(open(D+'order7_operator.json'))
L=[sp.Poly(sp.sympify(v,locals={'n':n}),n,domain='QQ') for v in o['polynomials']]
A=[sp.Poly(sp.sympify(v,locals={'n':n}),n,domain='QQ') for v in o['left_multipliers_zero']]
B=[sp.Poly(sp.sympify(v,locals={'n':n}),n,domain='QQ') for v in o['left_multipliers_half']]
C=sp.Poly(sp.sympify(o['common_divisor'],locals={'n':n}),n,domain='QQ')
def sh(p,i): return sp.Poly(p.as_expr().subs(n,n+i),n,domain='QQ')
def omul(X,Y):  # (sum X_i S^i)(sum Y_k S^k) = sum X_i Y_k(n+i) S^{i+k}
    R=[sp.Poly(0,n,domain='QQ')]*(len(X)+len(Y)-1)
    for i,x in enumerate(X):
        for k,y in enumerate(Y): R[i+k]=R[i+k]+x*sh(y,i)
    return R
AP=omul(A,P); BQ=omul(B,Q)
print('orders',len(P)-1,len(Q)-1,len(A)-1,len(B)-1,len(L)-1,'deg C',C.degree(), 'deg L',[p.degree() for p in L])
print('A*P == B*Q == C*L :', all(AP[k]==BQ[k]==C*L[k] for k in range(8)))
print('C coeffs all >0:', all(c>0 for c in C.all_coeffs()), ' L7 coeffs>0:', all(c>0 for c in L[7].all_coeffs()))
print('deg P, Q:', [p.degree() for p in P],[q.degree() for q in Q])
# conversion to raw
raw=json.load(open(D+'order7_raw_operator.json'))
Rr=[sp.sympify(v,locals={'n':n}) for v in raw['polynomials']]
M=sp.sympify(raw['normalization_multiplier'],locals={'n':n})
# (the exact conversion identity r_j = M p_j (prod (n+t)^4)/(prod (4n+t)) is checked in ore9b.py;
#  a direct sp.cancel of the huge rational expression is unreliable here)
# common content of raw coefficients
g=0
for r in Rr:
    for c in sp.Poly(r,n).all_coeffs(): g=sp.gcd(g,c)
print('gcd of all raw coefficients:',g)
print('raw leading coeff positive coeffs:', all(c>0 for c in sp.Poly(Rr[7],n).all_coeffs()), ' r0 at n: nonzero?')
print('time',time.time()-t0)
