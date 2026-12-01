"""Verify primitive P41 on external modular images and the exact counting prefix.

Save a portable signed-hex JSON archive readable by verify_euler_candidate.
Finite-prefix checks do not establish annihilation at every index.
"""

import argparse
import gzip
import hashlib
import json
from math import gcd
from pathlib import Path

import numpy as np
from flint import fmpz_poly


HERE=Path(__file__).resolve().parent
PREFIX=HERE.parents[1]/'solutions'/'P10_A264947'/'certificates'/'independent_a264947_n1_80_exact.txt'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path,help='trusted local integer .npy, allows Python integer objects')
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    a=np.load(args.input,allow_pickle=True)
    if a.shape!=(42,845) or any(type(i) is not int for i in a.flat) or int(a[-1,-1])<=0:
        raise ValueError('expected primitive order 41, degree 844 signed integer table')
    g=0
    for c in a.flat:g=gcd(g,c)
    if g!=1:raise ValueError('non-primitive integer table')
    for p in (998244353,1000000007):
        with np.load(HERE/f'actual_candidate_r41_p{p}.npz',allow_pickle=False) as z:
            ref=z['coefficients'].astype(np.int64)
        anchor=int(a[-1,-1])%p
        if not anchor or np.any(np.asarray(a%p,dtype=np.int64)!=(ref*anchor)%p):
            raise ArithmeticError(f'independent modular candidate mismatch at {p}')
    values={0:1}
    for line in PREFIX.read_text().splitlines():
        n,v=map(int,line.split());values[n]=v
    rows=[fmpz_poly(r.tolist()) for r in a]
    for n in range(40):
        if sum(q(n)*values[n+j] for j,q in enumerate(rows)):
            raise ArithmeticError(f'exact recurrence residual at n={n}')
    H=max(abs(v) for v in a.flat)
    obj={'format':'A264947-operator-hex-v1','order':41,'degree':844,'height_bits':H.bit_length(),
         'coefficients':[[format(v,'x') for v in row] for row in a]}
    raw=json.dumps(obj,separators=(',',':')).encode('ascii')
    with args.output.open('xb') as out:
        with gzip.GzipFile(filename='',mode='wb',fileobj=out,mtime=0,compresslevel=6) as gz:gz.write(raw)
    print(f'height_bits={H.bit_length()} anchor_bits={int(a[-1,-1]).bit_length()} nonzero={np.count_nonzero(a)} exact_indices=0..39 reference_primes=2 size={args.output.stat().st_size} sha256={hashlib.sha256(args.output.read_bytes()).hexdigest()}',flush=True)


if __name__=='__main__':main()
