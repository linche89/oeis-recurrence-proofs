"""Interpolate the compact order-20 type-31 or type-211 generator at selected primes."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from flint import fmpz, nmod_poly

from probe_period_residual import HERE, interpolate
from probe_period_gcrd import compact_window, normalized_rows, integer_prolongation, DATA, primitive_euler
import json
from verify_fifth_prolongation import fifth_euler_rows, mellin


def setup(component):
    global ORIGINAL, CONSTRAINTS, COMPONENT
    COMPONENT = component
    source = {"31":"spectral31","211":"combinatorics10"}[component]
    d = json.loads((DATA / source / f"orbit{component}_operator.json").read_text(encoding="utf-8"))
    ORIGINAL = [list(map(int, row)) for row in primitive_euler(d["coefficients"])]
    first, _ = integer_prolongation(component)
    ops = [first]
    if component=="211":
        ops.append(mellin(fifth_euler_rows()))
    CONSTRAINTS = [[list(map(int, row)) for row in op] for op in ops]


def image(job):
    p, directory = job
    path = directory / f"G{COMPONENT}_p{p}.npz"
    if path.exists():
        return
    if not fmpz(p).is_prime():
        raise ValueError(f"composite modulus {p}")
    a = [nmod_poly(row,p) for row in ORIGINAL]
    for i in (1000, 2500, 5000):
        try:
            basis = compact_window(a,CONSTRAINTS,i,600,p,20)
            xs, obs = normalized_rows(basis,p,i,570,20)
            table, _, _ = interpolate(xs,obs,p)
            break
        except (ValueError, ArithmeticError):
            if i == 5000:
                raise
    if table.shape != (21,{"31":250,"211":147}[COMPONENT]) or table[-1,-1] != 1:
        raise ArithmeticError(f"unexpected profile at {p}")
    with path.open("xb") as dest:
        np.savez_compressed(dest,p=p,Y=table.astype(np.uint32))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--primes",type=Path,default=HERE / "primes52.txt")
    ap.add_argument("--component",choices=["31","211"],default="31")
    ap.add_argument("--limit",type=int,default=100)
    ap.add_argument("--workers",type=int,default=3)
    ap.add_argument("--outdir",type=Path)
    args = ap.parse_args()
    if min(args.workers,args.limit)<1:
        ap.error("need a positive worker and prime count")
    args.outdir=args.outdir or (HERE / f"imgG{args.component}")
    args.outdir.mkdir(exist_ok=True,parents=True)
    primes=list(dict.fromkeys(map(int,args.primes.read_text().split())))[:args.limit]
    with ProcessPoolExecutor(max_workers=args.workers,initializer=setup,initargs=(args.component,)) as pool:
        for n,_ in enumerate(pool.map(image,[(p,args.outdir) for p in primes]),1):
            if n%20 == 0 or n == len(primes):
                print(f"{n} of {len(primes)} images",flush=True)
