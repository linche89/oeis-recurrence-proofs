"""Optional exact GMP Kronecker acceleration for univariate ZZ multiplication.

The standard SymPy multiplication remains the fallback. See the C++ source
for the strict coefficient bound ensuring unique signed digit recovery.
"""
import ctypes
from pathlib import Path
from sympy.polys.rings import PolyElement
from sympy.polys.domains import ZZ

_enabled=False

def enable():
    global _enabled
    if _enabled:
        return True
    location=Path(__file__).with_name('libinteger_poly_fast.so')
    if not location.exists():
        return False
    lib=ctypes.CDLL(str(location))
    lib.integer_poly_multiply.argtypes=[ctypes.c_char_p,ctypes.c_char_p]
    lib.integer_poly_multiply.restype=ctypes.c_void_p
    lib.integer_poly_free.argtypes=[ctypes.c_void_p]
    original=PolyElement.__mul__
    def multiply(a,b):
        if (isinstance(b,PolyElement) and a.ring==b.ring and a.ring.ngens==1
            and a.ring.domain==ZZ and a and b and a.degree()>=128 and b.degree()>=128
            and len(a)*len(b)>=40000):
            aa=' '.join(str(a.get((i,),0)) for i in range(a.degree()+1)).encode()
            bb=' '.join(str(b.get((i,),0)) for i in range(b.degree()+1)).encode()
            ptr=lib.integer_poly_multiply(aa,bb)
            if not ptr:
                raise ArithmeticError('exact Kronecker multiplication failed')
            try:
                cc=list(map(int,ctypes.string_at(ptr).split()))
            finally:
                lib.integer_poly_free(ptr)
            return a.ring.from_dict({(i,):ZZ(c) for i,c in enumerate(cc) if c})
        return original(a,b)
    PolyElement.__mul__=multiply
    _enabled=True
    return True


if __name__=='__main__':
    import random
    import time
    from sympy.polys.rings import ring
    rng=random.Random(20261128)
    R,t=ring('t',ZZ)
    checks=[]
    for na,nb,bits in [(220,240,20),(180,250,100),(250,300,500),(210,220,1300)]:
        a=R.from_dict({(i,):ZZ(rng.randrange(-2**bits,2**bits)) for i in range(na)})
        b=R.from_dict({(i,):ZZ(rng.randrange(-2**bits,2**bits)) for i in range(nb)})
        checks.append((a,b,a*b))
    assert enable()
    for a,b,expected in checks:
        assert a*b==expected
    print('PASS exact signed Kronecker against independent standard multiplication')
