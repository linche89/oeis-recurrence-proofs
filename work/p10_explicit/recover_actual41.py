"""Recover the full primitive P41 after a small projection detects its denominator.

The program checks every non-fitting prime in the frozen snapshot on every
coefficient and saves only projectively valid primitive candidates.
"""

import argparse
from math import gcd, lcm
from pathlib import Path
from random import Random
from time import perf_counter

import numpy as np
from probe_actual_lift import candidate_denominator, crt, read


def load(path):
    with np.load(path,allow_pickle=False) as z:
        return int(z['p']),z['Y']


def full_crt(paths, shape=(42,845)):
    # Treat each 4-prime block separately before incorporating it into the
    # high-precision accumulator. Arithmetic inside each block uses short ints.
    vals=None; mod=1
    for i in range(0,len(paths),4):
        y=None;q=1
        for path in paths[i:i+4]:
            p,a=load(path)
            if a.shape!=shape or int(a[-1,-1])!=1:
                raise ValueError('inconsistent operator shape or normalization')
            if y is None: y=a.astype(object)
            else: y=y+q*((a.astype(object)-y)*pow(q,-1,p)%p)
            q*=p
        if vals is None: vals=y
        else: vals=vals+mod*((y-vals)*pow(mod,-1,q)%q)
        mod*=q
    return vals,mod


def rational_den(x,mod,num_bits):
    # Standard rational reconstruction with numerator bounded by 2^num_bits.
    B=1<<num_bits
    r,a,s,b=mod,0,x,1
    while s>=B:
        q=r//s;r,a,s,b=s,b,r-q*s,a-q*b
    if not b or 2*B*abs(b)>=mod or gcd(s,b)!=1:
        return None
    return abs(b)


def centered(values, d, mod):
    a=(values*d)%mod
    return np.where(a>mod//2,a-mod,a)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    parser.add_argument('--pattern',default='c41_p*.npz',help="p,Y archives with a shared normalized shape")
    parser.add_argument('--fit',type=int,default=300)
    parser.add_argument('--hold',type=int,default=12,
                        help='number of excluded files to check initially; use 0 to check all')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    paths=sorted(args.directory.glob(args.pattern))
    if args.fit<3 or len(paths)<args.fit+2: raise ValueError('need extra primes beyond the fit')
    hold=paths[args.fit:]
    if args.hold: hold=hold[:args.hold]
    shape=load(paths[0])[1].shape
    rng=Random(264947); coords=rng.sample(range(int(np.prod(shape))-1),20)
    records=[read(path,coords) for path in paths[:args.fit]+hold[:2]]
    val,mod=crt(records[:-2]); proposed=candidate_denominator(val,mod,records[-2:],8)
    if not proposed: raise ArithmeticError('no projected denominator')
    d,w=proposed
    print(f'fit={args.fit} modulus_bits={mod.bit_length()} projected_denominator_bits={d.bit_length()}',flush=True)
    started=perf_counter(); values,mm=full_crt(paths[:args.fit],shape); assert mm==mod
    print(f'full CRT seconds={perf_counter()-started:.2f}',flush=True)
    p_check,y_check=load(hold[0])
    for attempt in range(8):
        a=centered(values,d,mod)
        mask=np.asarray(a%p_check,dtype=np.int64)!=((d%p_check)*y_check.astype(np.int64))%p_check
        if not np.any(mask):break
        print(f'attempt={attempt} failed_coefficients={np.count_nonzero(mask)}',flush=True)
        den=d
        for idx in list(zip(*np.nonzero(mask)))[::max(1,np.count_nonzero(mask)//20)]:
            for bits in range(mod.bit_length()-512,mod.bit_length()//3,-256):
                b=rational_den(int(values[idx]),mod,bits)
                if not b: continue
                val=(b*int(values[idx]))%mod
                if 2*val>mod: val-=mod
                if (int(y_check[idx])*b-val)%p_check==0:
                    den=lcm(den,b);break
        if den==d: raise ArithmeticError('unrecovered coefficient(s) at available precision')
        d=den
    else:raise ArithmeticError('no common denominator')
    g=0
    for v in a.flat:
        g=gcd(g,abs(int(v)))
        if g==1:break
    a=a//g
    for path in hold:
        p,y=load(path); anchor=int(a[-1,-1])%p
        if not anchor or np.any(np.asarray(a%p,dtype=np.int64)!=(anchor*y.astype(np.int64))%p):
            raise ArithmeticError(f'full coefficient comparison failed mod {p}')
    bound=max(abs(int(v)).bit_length() for v in a.flat)
    print(f'primitive height={bound} normalization_bits={int(a[-1,-1]).bit_length()} content={g} holdouts={len(hold)} all_coefficients={a.size} seconds={perf_counter()-started:.2f}',flush=True)
    if args.output.exists(): raise FileExistsError(args.output)
    np.save(args.output,a,allow_pickle=True)


if __name__=='__main__':main()
