#!/usr/bin/env python3
"""Exact Gaussian mixed-moment proof of A172572 and A172671 recurrences."""
from functools import lru_cache
from math import comb, factorial
from itertools import combinations
from pathlib import Path
import json
import sympy as s

n=s.symbols("n", integer=True, positive=True)

def transfer(epsilon):
    keys=[2,4,6] if epsilon==-1 else [0,2,4,6]
    dim=len(keys)
    zero=s.zeros(1,dim)
    @lru_cache(None)
    def M(r,k):
        if r<0 or k<0 or k>6:
            raise ValueError((r,k))
        if (r+k)%2:
            return zero.copy()
        if r==0:
            if epsilon==-1 and k==0:
                return s.Matrix([[5*n,0,0]])
            return s.eye(dim)[keys.index(k),:]
        if epsilon==-1 and k==1:
            out=(r*M(r-1,0)+5*n*r*M(r-1,2)+20*n*n*M(r,3))/(4*n+r+1)
        else:
            out=zero.copy()
            if r>=2:
                out+=(r-1)*M(r-2,k)
            if k<6:
                out+=(6-k)*n*M(r-1,k+1)
            if k:
                out+=epsilon*k*M(r-1,k-1)
            out/=1+epsilon*k
        return out.applyfunc(s.cancel)
    def shifted(k):
        return sum((comb(6-k,j)*(epsilon*n)**j*M(6-k-j,j)
                    for j in range(7-k)),zero.copy()).applyfunc(s.factor)
    T=s.Matrix.vstack(*(shifted(k) for k in keys))
    if epsilon==-1:
        assert all(s.cancel(x)==0 for x in shifted(0)-5*(n+1)*shifted(2))
    return keys,T


def original_operator(epsilon):
    if epsilon==-1:
        return [
            20250*(n+1)*(3*n+1)*(3*n+2)*(3*n+4)*(3*n+5)*(3*n+7)*(3*n+8)*(62*n*n+341*n+470),
            -9*(3*n+4)*(3*n+5)*(3*n+7)*(3*n+8)*(31372*n**5+313720*n**4+1227805*n**3+2354425*n*n+2220988*n+827860),
            -9*(n+2)*(3*n+7)*(3*n+8)*(5084*n**6+68634*n**5+383756*n**4+1137319*n**3+1884032*n*n+1653960*n+601185),
            (n+2)*(n+3)**5*(2*n+5)*(62*n*n+217*n+191),
        ]
    return [
        416745*(n+1)*(3*n+1)*(3*n+2)*(3*n+4)*(3*n+5)*(3*n+7)*(3*n+8)*(3*n+10)*(3*n+11)*(3784*n**4+47300*n**3+219945*n*n+450988*n+344237),
        9*(3*n+4)*(3*n+5)*(3*n+7)*(3*n+8)*(3*n+10)*(3*n+11)*(29681696*n**7+504588832*n**6+3602458816*n**5+14001842392*n**4+32010306742*n**3+43078657918*n*n+31639900193*n+9799573455),
        -9*(n+2)*(3*n+7)*(3*n+8)*(3*n+10)*(3*n+11)*(10844944*n**8+222321352*n**7+1973930222*n**6+9916013134*n**5+30831383530*n**4+60768378830*n**3+74160044251*n*n+51243135187*n+15352797306),
        -(n+2)*(n+3)**3*(3*n+10)*(3*n+11)*(3799136*n**7+72183584*n**6+579689880*n**5+2548427912*n**4+6617561702*n**3+10141503096*n*n+8487349821*n+2991586122),
        (n+2)*(n+3)**3*(3784*n**4+32164*n**3+100749*n*n+137862*n+69678)*(n+4)**5,
    ]


def verify_operator(epsilon,T):
    coeff=original_operator(epsilon)
    dim=T.rows
    product=s.eye(dim)
    scaling=s.Integer(1)
    total=s.zeros(1,dim)
    for k,pk in enumerate(coeff):
        ell=s.Matrix([[5*(n+k),0,0]]) if epsilon==-1 else s.Matrix([[1,0,0,0]])
        row=(ell*product).applyfunc(s.cancel)
        total+=pk*scaling*row
        total=total.applyfunc(s.cancel)
        if k<len(coeff)-1:
            product=(T.subs(n,n+k)*product).applyfunc(s.cancel)
            scaling*=s.prod(3*(n+k)+j for j in range(1,4))/(n+k+1)**6
    assert all(x==0 for x in total),total
    print(f"PASS: epsilon={epsilon}, exact original order-{len(coeff)-1} operator vanishes on the moment system.",flush=True)


def gaussian_poly_moment(poly,x):
    poly=s.Poly(s.expand(poly),x)
    value=s.Integer(0)
    for (power,),coefficient in poly.terms():
        if power%2==0:
            value+=coefficient*s.factorial2(power-1)
    return value


def verify_values(epsilon,keys,T):
    x=s.symbols("x")
    polys=[s.Integer(1),x]
    for k in range(1,9):
        polys.append(s.expand(x*polys[-1]+epsilon*k*polys[-2]))
    state=s.Matrix([gaussian_poly_moment(polys[1]**(6-k)*polys[0]**k,x) for k in keys])
    vals=[1]
    for k in range(1,9):
        raw=5*k*state[0] if epsilon==-1 else state[0]
        direct=gaussian_poly_moment(polys[k]**6,x)
        assert raw==direct
        a=s.cancel(s.factorial(3*k)*raw/s.factorial(k)**6)
        assert a.is_Integer
        vals.append(int(a))
        state=T.subs(n,k)*state
        assert all(v.is_Integer for v in state)
    expected=[1,90,67950,90291600,154700988750] if epsilon==-1 else [1,90,202410,747558000,3536978063850]
    assert vals[:len(expected)]==expected
    @lru_cache(None)
    def count_rows(residual):
        if not any(residual):
            return 1
        result=0
        for i,j in combinations(range(6),2):
            if residual[i] and residual[j]:
                nxt=list(residual);nxt[i]-=1;nxt[j]-=1
                result+=count_rows(tuple(sorted(nxt)))
        if epsilon==1:
            for i in range(6):
                if residual[i]>=2:
                    nxt=list(residual);nxt[i]-=2
                    result+=count_rows(tuple(sorted(nxt)))
        return result
    assert vals==[count_rows((k,)*6) for k in range(9)]
    # n=0 is outside the transfer proof (Q_{-1} is undefined).
    coeff=original_operator(epsilon)
    assert sum(int(p.subs(n,0))*vals[j] for j,p in enumerate(coeff))==0
    print(f"PASS: epsilon={epsilon}, original row-definition DP, polynomial Gaussian moments through n=8, and the n=0 recurrence.",flush=True)
    print(vals,flush=True)
    return vals


def main():
    output={}
    for epsilon in [-1,1]:
        keys,T=transfer(epsilon)
        print(f"epsilon={epsilon}, keys={keys}, T(n)=",flush=True)
        print(T,flush=True)
        verify_operator(epsilon,T)
        vals=verify_values(epsilon,keys,T)
        output[str(epsilon)]={"keys":keys,"T":[[str(v) for v in T.row(i)] for i in range(T.rows)],"values":vals}
    (Path(__file__).parent/"transfer_matrices.generated.json").write_text(json.dumps(output,indent=2)+"\n")
    print("ALL CHECKS PASSED: both original recurrences are proved.",flush=True)


if __name__=="__main__":
    main()
