"""Single hypergeometric sum formula derived from the weighted kernel, A215562."""
from fractions import Fraction
from math import comb

def general_binom(top,k):
    result=Fraction(1)
    for j in range(k):result=result*(top-j)/(j+1)
    return result

def components(n):
    """Return the alpha=0 and alpha=1/2 sums; a(n)=S_half-S_zero."""
    if n==0:raise ValueError('The empty word is handled separately.')
    sums=[]
    for alpha in [Fraction(0),Fraction(1,2)]:
        value=Fraction(0)
        for ell in range(n):
            value += (Fraction(2**(2*ell+3)*comb(4*n,ell)*(4*n-3-3*ell),
                              (2*n-1-ell)**2)*comb(2*n-1-ell,n-1-ell)**2
                      *general_binom(2*n+alpha,ell+2))
        sums.append(value)
    return sums

def single_sum(n):
    if n==0:return 1
    x,y=components(n)
    result=y-x
    assert result.denominator==1
    return result.numerator

def mod_components(n,p):
    if n==0:return (0,1)
    inv=lambda x:pow(int(x)%p,-1,p)
    # ell=0 and one rational ratio update for each component.
    pref=8*(4*n-3)*pow(comb(2*n-1,n-1)%p,2,p)*inv(2*n-1)**2%p
    sums=[]
    for alpha in [0,inv(2)]:
        v=pref*(2*n+alpha)*(2*n+alpha-1)*inv(2)%p
        total=v
        for ell in range(n-1):
            v=v*4*(4*n-ell)*(n-1-ell)**2*(2*n+alpha-2-ell)%p
            v=v*(4*n-6-3*ell)*inv((ell+1)*(ell+3)*(2*n-2-ell)**2*(4*n-3-3*ell))%p
            total=(total+v)%p
        sums.append(total)
    return tuple(sums)

if __name__=='__main__':
    from positive_formula import coefficient_formula, direct
    import numpy as np
    from pathlib import Path
    for n in range(11):
        a=single_sum(n)
        assert a==coefficient_formula(n)==direct(n),(n,a)
        s0,sh=mod_components(n,1000000007)
        assert (sh-s0)%1000000007==a%1000000007
        print(n,a,components(n) if n else '',flush=True)
    old=np.loadtxt(Path(__file__).with_name('terms_mod_1000000007.txt'),dtype=np.int64)
    out=[]
    fact=1
    for n in range(len(old)):
        if n:fact=fact*n%1000000007
        s0,sh=mod_components(n,1000000007)
        a=(sh-s0)%1000000007
        assert a==old[n,1],(n,a,old[n,1])
        out.append((n,s0,sh))
    np.savetxt(Path(__file__).with_name('components_mod.txt'),out,fmt='%d')
    print('PASS original counting n<=10; independently derived prior formula n<=650.')
