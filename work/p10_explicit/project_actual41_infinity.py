"""Infer the first layer at infinity of the order-41 right factor from a P52 image.

All conclusions about an integer P41 condition on right divisibility and its
indicated top symbol at the supplied primes. No actual sequence samples or
compact order-49 operator are required. Coefficients ascend in shift order.
"""

import argparse
from pathlib import Path
from time import perf_counter

import numpy as np
from flint import fmpz_poly, nmod_poly


def integral_symbol():
    x = fmpz_poly([0,1])
    polys = [(x+1,1),(x+9,1),(x+12,1),(x+24,1),(x-81,1),(x-6,1),
             (x+27,2),(2*x-3,3),(x-3,4),(x-9,5),(x+3,7),(x-1,8),
             (x*x+18*x-27,2),(x*x+74*x-3,1)]
    value = fmpz_poly([1])
    for base, power in polys:
        value *= base**power
    return value


def first_layer(path, symbol):
    with np.load(path, allow_pickle=False) as z:
        legacy = 'p' in z
        p = int(z['p' if legacy else 'prime'])
        array = z['Y' if legacy else 'coefficients']
    if array.shape != (53,97) or array.dtype.kind not in 'iu' or int(array[-1,-1]) != 1:
        raise ValueError(f'invalid P52 table {path}')
    F = nmod_poly([int(v)%p for v in symbol],p)*pow(int(symbol.leading_coefficient()),-1,p)
    B0 = nmod_poly(array[:,-1].tolist(),p)
    G, rem = divmod(B0,F)
    if rem:
        raise ValueError(f'top symbol fails divisibility mod {p}')
    d, inv, _ = G.xgcd(F)
    if not d.is_one():
        raise ValueError(f'top factors overlap mod {p}')
    B1 = nmod_poly(array[:,-2].tolist(),p)-B0*int(array[-1,-2])
    # Modulo u^2, u=1/n is unchanged by every shift n -> n+i.
    A1 = (B1*inv) % F
    return p, np.asarray([int(A1[i]) for i in range(F.degree())],dtype=np.uint32)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path',type=Path,help='one modular P52 file or directory of c52_p*.npz')
    parser.add_argument('--check-reference',type=Path,help='complete primitive P41.npz at the same prime')
    parser.add_argument('--output',type=Path,help='save primes and 41 normalized 1/n coefficients')
    args = parser.parse_args()
    src = sorted(args.path.glob('c52_p*.npz')) if args.path.is_dir() else [args.path]
    if not src:
        raise ValueError('no input files')
    t = perf_counter()
    symbol = integral_symbol()
    outputs = [first_layer(path,symbol) for path in src]
    primes = np.array([p for p,_ in outputs],dtype=np.int64)
    if len(primes)!=len(set(map(int,primes))):
        raise ValueError('duplicate primes')
    coords = np.array([v for _,v in outputs],dtype=np.uint32)
    if args.check_reference:
        with np.load(args.check_reference,allow_pickle=False) as z:
            p, a = int(z['prime']), z['coefficients'].astype(np.int64)
            if a.shape != (42,845) or int(a[-1,-1]) != 1:
                raise ValueError('invalid reference factor')
        loc, = np.nonzero(primes == p)
        if len(loc)!=1 or not np.array_equal(coords[loc[0]],(a[:-1,-2]-a[:-1,-1]*a[-1,-2])%p):
            raise ArithmeticError('factor extraction disagrees with complete P41')
        print(f'agrees with complete reference P41 mod {p}')
    if args.output:
        np.savez_compressed(args.output,primes=primes,first_layer=coords)
    print(f'processed {len(src)} P52 files, elapsed {perf_counter()-t:.3f}s')


if __name__ == '__main__':
    main()
