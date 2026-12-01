"""Exact order-eight state source for the type-22 residual.

Run without arguments for the characteristic-zero right-factor certificate.
An optional modular candidate also gets a complete Ore division by K and a
window rank check on the induced eight-dimensional state.
"""

import argparse
import gzip
import json
from pathlib import Path

import numpy as np
from flint import fmpz_poly, nmod_mat, nmod_poly

from check_actual_right_factor import checked_quotient
from verify661_local import SPEC, X, load_components, verify_component


K4 = [[0, 56457, 144612, 98496, 19008],
      [-135612, -447090, -506712, -251328, -46464],
      [32244, 204632, 358960, 205888, 36608],
      [8172, -21726, -87656, -57408, -9856],
      [-1284, 367, 6316, 4352, 704]]


def fixed_source():
    """Return H,D with literal integer-polynomial identity D L22 = H K."""
    op = load_components()["22"]
    factor = [fmpz_poly(row) for row in K4]
    r = len(factor)-1
    quotient = [X*0]*(len(op)-r)
    denominator = X*0+1
    remainder = op.copy()
    for k in reversed(range(len(quotient))):
        top = remainder.pop()
        shifted = [f(X+k) for f in factor]
        common = top.gcd(shifted[-1])
        scale, coefficient = shifted[-1]//common, top//common
        denominator *= scale
        quotient = [q*scale for q in quotient]
        quotient[k] += coefficient
        remainder = [a*scale for a in remainder]
        for j,b in enumerate(shifted[:-1]):
            remainder[k+j] -= coefficient*b
        content = denominator
        for z in quotient+remainder:
            content = content.gcd(z)
        denominator //= content
        quotient = [q//content for q in quotient]
        remainder = [q//content for q in remainder]
    product = [X*0]*len(op)
    for k,q in enumerate(quotient):
        for j,f in enumerate(factor):
            product[k+j] += q*f(X+k)
    if any(remainder) or product != [denominator * f for f in op]:
        raise ArithmeticError("exact right factor identity failed")
    return quotient, denominator


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("candidate",nargs="?",type=Path)
    args = ap.parse_args()
    h,d = fixed_source()
    print(f"D L22 = H K over Z[n][S]: ord K=4 deg K=4 ord H={len(h)-1} "
          f"deg H={max(f.degree() for f in h)} deg D={d.degree()}")
    if args.candidate is None:
        return
    if args.candidate.name.endswith(".json.gz"):
        with gzip.open(args.candidate,"rt",encoding="ascii") as stream:
            obj=json.load(stream)
        if obj.get("format") != "A264947-operator-hex-v1":
            raise ValueError("invalid public integer operator format")
        candidate=[fmpz_poly([int(c,16) for c in row]) for row in obj["coefficients"]]
        ops=load_components()
        ops["K4"]=[fmpz_poly(row) for row in K4]
        for label, path in (("B","global10/common_211_31_order4.json"),
                            ("C","combinatorics10/common_22_211_order4.json")):
            source=json.loads((SPEC.parents[1]/path).read_text(encoding="utf-8"))
            ops[label]=[fmpz_poly(c) for c in source["coefficients"]]
        for label in ("4","1111","K4","B"):
            adeg=verify_component(candidate,ops[label])
            print(f"exact right factor {label}; endpoint degree {adeg}")
        for label in ("C","22"):
            try:
                verify_component(candidate,ops[label])
            except ValueError as error:
                if not str(error).startswith("non-polynomial quotient at multiplier shift "):
                    raise
                print(f"excluded right factor {label}: {error}")
            else:
                raise ArithmeticError(f"unexpected right factor {label}")
        return
    with np.load(args.candidate,allow_pickle=False) as data:
        prime=int(data["p"] if "p" in data else data["prime"])
        arr=data["Y"] if "Y" in data else data["coefficients"]
    candidate=[nmod_poly(row.tolist(),prime) for row in arr]
    checked_quotient(candidate,[nmod_poly(row,prime) for row in K4],prime)
    from probe_period_residual import image
    from probe_period_gcrd import fundamental,standard_values
    l22=[list(map(int,f)) for f in load_components()["22"]]
    origin=1000
    state=fundamental(standard_values(l22,origin,160+len(arr),prime),prime)
    residual=image(prime,origin,state,arr)
    rank=nmod_mat(residual.tolist(),prime).rank()
    if rank != 8:
        raise ArithmeticError(f"unexpected image dimension {rank}")
    print(f"K right-divides candidate modulo {prime}; residual sample rank=8")


if __name__=="__main__":
    main()
