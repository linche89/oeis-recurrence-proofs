"""Extract an order-41 modular direction from P52 and the period-restricted states.

This computes no polynomial order-49 table. The order, degree, validation
window and optional exact Ore division are checks over the specified prime.
They do not certify a characteristic-zero recurrence.

    python period41_image.py img52/c52_p2147470771.npz --output P41.npz
"""

import argparse
import json
from functools import lru_cache
from pathlib import Path

import numpy as np
from flint import fmpz, nmod_mat, nmod_poly

from probe_period_residual import image, interpolate
from probe_period_gcrd import DATA, compact_window, fundamental, integer_prolongation
from probe_period_gcrd import mod_dot, normalized_rows, primitive_euler, standard_values
from verify_fifth_prolongation import fifth_euler_rows, mellin


@lru_cache(maxsize=1)
def inputs():
    spec = json.loads((DATA/"global10"/"recurrence_spec.json").read_text(encoding="utf-8"))
    original = {i["label"]:i["coefficients"] for i in spec["components"]}
    models = {}
    for label, directory in (("31", "spectral31"), ("211", "combinatorics10")):
        a = json.loads((DATA/directory/f"orbit{label}_operator.json").read_text(encoding="utf-8"))
        old = [list(map(int,f)) for f in primitive_euler(a["coefficients"])]
        first, divisor = integer_prolongation(label)
        constraints = [[list(map(int,v)) for v in first]]
        if label == "211":
            constraints.append([list(map(int,v)) for v in mellin(fifth_euler_rows())])
        models[label] = old, constraints
    return original, models


def observations(p, start, length):
    original, models = inputs()
    blocks = []
    for label in ("4", "31", "22", "211", "1111"):
        if label in models:
            old, cons = models[label]
            state = compact_window([nmod_poly(row,p) for row in old], cons, start, length, p, 20)
        else:
            rows = original[label]
            state = fundamental(standard_values(rows, start, length-len(rows)+1, p), p)
        blocks.append(state)
    data = np.column_stack(blocks)
    rref, rank = nmod_mat(data[:80].tolist(),p).rref()
    if rank != 49:
        raise ArithmeticError(f"combined period state rank {rank}, expected 49")
    piv = [next(j for j in range(rref.ncols()) if rref[i,j]) for i in range(rank)]
    return data[:,piv].copy()


def extract(p, poly, start=1000, count=2048, point=False):
    if poly.shape != (53,97) or not fmpz(p).is_prime() or not 2**20 < p < 2**31:
        raise ValueError("expected a (52,96) table over a large 31-bit-compatible prime")
    joined = observations(p,start,count+132)
    residuals = image(p,start,joined,poly)
    null, size = nmod_mat(residuals[:80].tolist(),p).nullspace()
    if size != 41:
        raise ArithmeticError(f"numerical intersection dimension {size}, expected 41")
    kernel = np.array(null.tolist(),dtype=np.int64)[:,:size].copy()
    if np.any(mod_dot(residuals,kernel,p)):
        raise ArithmeticError("period-kernel direction failed a later P52 residual")
    states = mod_dot(joined,kernel,p)
    xs, rows = normalized_rows(states,p,start,count,41)
    if point:
        return xs, rows
    table, fit, hold = interpolate(xs, rows, p)
    if table.shape != (42,845):
        raise ArithmeticError(f"unexpected normalized result shape {table.shape}")
    return table, fit, hold


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--start",type=int,default=1000)
    parser.add_argument("--samples",type=int,default=2048)
    parser.add_argument("--point-values",action="store_true",
                        help="only retain projective evaluations; samples may be 1")
    parser.add_argument("--verify-product",action="store_true",
                        help="also check the full polynomial Ore identity modulo p")
    args=parser.parse_args()
    if args.output.exists() or args.output.suffix!=".npz":
        parser.error("choose a new .npz output")
    if args.samples<1 or (not args.point_values and args.samples<1800):
        parser.error("interpolation requires at least 1800 samples")
    with np.load(args.archive,allow_pickle=False) as z:
        p = int(z["p"] if "p" in z else z["prime"])
        poly = z["Y"] if "Y" in z else z["coefficients"]
    if args.point_values:
        xs,vals=extract(p,poly,args.start,args.samples,True)
        payload={"p":p, "xs":xs, "vals":vals}
        print(f"p={p} regular normalized evaluations={len(xs)}")
    else:
        table,fit,hold=extract(p,poly,args.start,args.samples)
        if args.verify_product:
            from check_actual_right_factor import checked_quotient
            checked_quotient([nmod_poly(r.tolist(),p) for r in poly],
                             [nmod_poly(r.tolist(),p) for r in table],p)
        payload={"p":p,"Y":table}
        print(f"p={p} order=41 degree=844 fit={fit} holdout={hold} "
              f"ore_product_checked={args.verify_product}")
    with args.output.open("xb") as out:
        np.savez_compressed(out,**payload)


if __name__=="__main__":
    main()
