"""Certify the fixed 22/211 subsystem and its integer 20-dimensional subspace.

This establishes the algebraic inclusions used for the 41st-order actual
recurrence; the initial residuals and its observation rank are separate checks.
All right divisions below are over characteristic zero.
"""

import argparse
import gzip
import json
from pathlib import Path
from time import perf_counter

from flint import fmpz_poly

from period41_image import fifth_euler_rows, integer_prolongation, mellin
from verify661_local import integer_content, load_components, verify_component


HERE=Path(__file__).resolve().parent


def read(filename,shape):
    with gzip.open(HERE/filename,"rt",encoding="ascii") as stream:
        obj=json.load(stream)
    if obj.get("format")!="A264947-operator-hex-v1":
        raise ValueError(f"unknown integer format in {filename}")
    rows=[fmpz_poly([int(v,16) for v in r]) for r in obj["coefficients"]]
    if (len(rows)-1,max(q.degree() for q in rows))!=shape or not rows[-1] or integer_content(rows)!=1:
        raise ValueError(f"incorrect dimensions or nonprimitive operator in {filename}")
    return rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cert-dir",type=Path,default=HERE)
    parser.add_argument("--candidate",type=Path,default=HERE/"actual41_primitive.json.gz")
    args=parser.parse_args()
    old=load_components()
    g=read((args.cert_dir/"compact211_primitive.json.gz").resolve(),(20,146))
    lam=read((args.cert_dir/"compact_pair28_primitive.json.gz").resolve(),(28,285))
    k=read((args.cert_dir/"residual_pair_K20.json.gz").resolve(),(20,162))
    p=read(args.candidate.resolve(),(41,844))
    first=integer_prolongation("211")[0]
    while not first[-1]:
        first.pop()
    checks=[("original 211 / G211",old["211"],g),
            ("first 211 / G211",first,g),
            ("fifth 211 / G211",mellin(fifth_euler_rows()),g),
            ("Lambda / L22",lam,old["22"]),
            ("Lambda / G211",lam,g),
            ("Lambda / K20",lam,k),
            ("P41 / K20",p,k)]
    for label,op,factor in checks:
        start=perf_counter()
        cap=verify_component(op,factor)
        print(f"PASS {label}: polynomial denominator factor degree={cap} ({perf_counter()-start:.1f}s)",
              flush=True)
    print("The compact pair has the certified order-28 common operator Lambda.")
    print("Its order-20 subspace killed by K20 is killed by P41.")


if __name__=="__main__":
    main()
