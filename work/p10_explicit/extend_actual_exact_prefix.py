"""Supplement cached genuine traces until their modulus determines a(last) exactly.

Only obtains counting-sequence residues from the certified bootstrap. No
scalar-operator fitting, and existing input archives are never modified.
"""

import argparse
from math import prod
from multiprocessing import Pool
from pathlib import Path
import sys
from time import perf_counter

import numpy as np
from flint import fmpz


HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'solutions'/'P10_A264947'/'code'/'independent'))
from generate_actual_terms import generate
from verify_actual41_exact_prefix import max_count


def one(args):
    p,n,folder=args
    try:
        a=generate(p,n)
    except (ArithmeticError,ValueError,ZeroDivisionError) as exc:
        return p,str(exc)
    file=folder/f'a_p{p}.npy'
    with file.with_suffix('.tmp').open('wb') as out:np.save(out,a,allow_pickle=False)
    file.with_suffix('.tmp').replace(file)
    return p,None


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('existing',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--last',type=int,default=5650)
    parser.add_argument('--workers',type=int,default=4)
    args=parser.parse_args()
    if args.existing.resolve()==args.output.resolve():raise ValueError('use isolated output directory')
    args.output.mkdir(exist_ok=True,parents=True)
    old={int(f.stem[3:]) for f in args.existing.glob('a_p*.npy') if len(np.load(f,mmap_mode='r',allow_pickle=False))>args.last}
    new={int(f.stem[3:]) for f in args.output.glob('a_p*.npy') if len(np.load(f,mmap_mode='r',allow_pickle=False))>args.last}
    m=prod(old|new);threshold=max_count(args.last);probe=1_750_000_001;seen=old|new
    print(f'baseline={len(seen)} product_bits={m.bit_length()} target_bits={threshold.bit_length()}',flush=True)
    t=perf_counter();done=0
    with Pool(args.workers) as pool:
        while m<=threshold:
            proposed=m;jobs=[]
            while proposed<=threshold:
                p=probe;probe-=2
                if p in seen or not fmpz(p).is_prime():continue
                jobs.append((p,args.last,args.output));seen.add(p);proposed*=p
            for p,err in pool.imap_unordered(one,jobs):
                if err: print(f'skipped prime {p}: {err}',flush=True)
                else:m*=p;done+=1
    print(f'new_traces={done} product_bits={m.bit_length()} last={args.last} seconds={perf_counter()-t:.2f}',flush=True)


if __name__=='__main__':main()
