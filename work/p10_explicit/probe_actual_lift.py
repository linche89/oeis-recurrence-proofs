"""Projective CRT diagnosis and certified height bound on a scalar operator line.

Reads p,Y archives, assumes the last array coordinate normalizes to 1 at
all primes. Fixed deterministic coordinate choices are used in the proof.
"""

import argparse
from math import gcd
from pathlib import Path
from random import Random
from time import perf_counter

import numpy as np
from flint import fmpz, fmpz_mat
from certify_height_projection import height_lower_bound


def crt(rows):
    vals = [0]*len(rows[0][1]); modulus=1
    for p, row in rows:
        inv=pow(modulus,-1,p)
        vals=[v+modulus*((int(a)-v)*inv%p) for a,v in zip(row,vals)]
        modulus*=p
    return vals,modulus


def basis(vals,modulus):
    dim=len(vals)+1
    return fmpz_mat([[1]+vals]+[[modulus if j==i else 0 for j in range(dim)] for i in range(1,dim)])


def centered(a,m):
    a%=m
    return a-m if 2*a>m else a


def read(path,coords):
    with np.load(path,allow_pickle=False) as z:
        p=int(z['p']);y=z['Y']
    if int(y.flat[-1])!=1 or not fmpz(p).is_prime():
        raise ValueError(f'invalid normalization or prime in {path}')
    return p, y.ravel()[coords].tolist()


def candidate_denominator(values, mod, checks, k):
    # Compare extra coordinates and held-out primes, even for a short LLL
    # row that agrees at the sampled coordinates but represents noise.
    reduced=basis(values[:k],mod).lll()
    for i in range(reduced.nrows()):
        d=abs(int(reduced[i,0]))
        if d==0 or gcd(d,mod)!=1:
            continue
        w=[centered(d*v,mod) for v in values]
        if all((d*int(a)-v)%p==0 for p,row in checks for a,v in zip(row,w)):
            return d,w
    return None


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dir',type=Path)
    parser.add_argument('--pattern',default='c41_p*.npz')
    parser.add_argument('--limit',type=int)
    parser.add_argument('--skip',type=int,default=0)
    parser.add_argument('--coordinates',type=int,default=10)
    parser.add_argument('--seed',type=int,default=264947)
    parser.add_argument('--bound-only',action='store_true')
    parser.add_argument('--recover-only',action='store_true')
    args=parser.parse_args()
    if args.coordinates<1 or (args.bound_only and args.recover_only):
        parser.error('invalid coordinate count or flags')
    paths=sorted(args.dir.glob(args.pattern))[args.skip:]
    if args.limit is not None: paths=paths[:args.limit]
    if len(paths)<4: raise ValueError('need at least four files')
    with np.load(paths[0],allow_pickle=False) as z:
        shape=z['Y'].shape
    coords=Random(args.seed).sample(range(int(np.prod(shape))-1),args.coordinates+12)
    t=perf_counter(); records=[read(path,coords) for path in paths]
    if len({p for p,_ in records})!=len(paths): raise ValueError('duplicate primes')
    vals,mod=crt(records[:-2]); last=records[-2:]
    print(f'snapshot={len(paths)} fit_bits={mod.bit_length()} projection={args.coordinates} seed={args.seed}',flush=True)
    if not args.bound_only:
        ans=candidate_denominator(vals,mod,last,args.coordinates)
        if ans:
            d,w=ans
            print(f'projected lift passed two holdouts: d_bits={d.bit_length()} sampled_height_bits={max(d.bit_length(),max(abs(a).bit_length() for a in w))} denominator_hex={d:x}',flush=True)
        else:
            print('no sampled denominator passed two held-out primes',flush=True)
    if not args.recover_only:
        vals, mod=crt(records)
        lb=min(mod,height_lower_bound(basis(vals[:args.coordinates],mod)))
        print(f'certified_bits={lb.bit_length()} modulus_bits={mod.bit_length()} first_prime={records[0][0]} last_prime={records[-1][0]} seconds={perf_counter()-t:.2f}',flush=True)


if __name__=='__main__':
    main()
