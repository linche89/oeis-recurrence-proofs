"""Verify characteristic-zero compact right factors by exact banded Ore reduction.

    python verify_compact_generator.py 31 old
    python verify_compact_generator.py 31 first
    python verify_compact_generator.py 31 candidate --candidate actual41_primitive.npy

At every step the working residual equals one shifted leading coefficient times
the true rational right-division residual. Each proposed cancellation is checked
in Q[n]. Reject unless the final remainder vanishes coefficient by coefficient.
"""

import argparse
import json
from pathlib import Path
from time import perf_counter

import numpy as np
from flint import fmpq_poly, fmpz_poly

from probe_period_residual import DATA, HERE, integer_prolongation
from verify_euler_candidate import read_recurrence
from verify_fifth_prolongation import fifth_euler_rows, mellin


def right_divisible(dividend, factor):
    x = fmpq_poly([0,1])
    original = [fmpq_poly(q) for q in dividend]
    divisor = [fmpq_poly(q) for q in factor]
    order = len(divisor)-1
    if not divisor[-1] or len(original)<len(divisor):
        return False
    previous = fmpq_poly([1])
    active = {}
    for i in reversed(range(len(original)-order)):
        shifted = [a(x+i) for a in divisor]
        leading = shifted[-1]
        top = active[i+order] if active else original[i+order]
        following = {}
        for j in range(i,i+order):
            current = active[j] if j in active else previous*original[j]
            # previous is the only denominator of the current proper
            # rational residual. At the next step propose leading as the
            # new denominator. The exact polynomial division checks this.
            q, remainder = divmod(leading*current-top*shifted[j-i],previous)
            if remainder:
                raise ArithmeticError(f"banded cancellation failed at shift {i}, column {j}")
            following[j] = q
        previous,active = leading,following
    return all(not q for q in active.values())


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("component",choices=["31","211"])
    parser.add_argument("source",choices=["old","first","fifth","candidate"])
    parser.add_argument("--candidate",type=Path)
    parser.add_argument("--factor",type=Path)
    args=parser.parse_args()
    if bool(args.candidate)!=(args.source=="candidate") or (args.source=="fifth" and args.component!="211"):
        parser.error("invalid source/component/candidate combination")
    factor=read_recurrence(args.factor or (HERE / f"compact{args.component}_primitive.npy"))
    if len(factor)!=21 or max(a.degree() for a in factor)!={"31":249,"211":146}[args.component]:
        raise ArithmeticError("unexpected compact factor shape")
    if args.source=="old":
        spec=json.loads((DATA/"global10/recurrence_spec.json").read_text(encoding="utf-8"))
        rows=next(entry["coefficients"] for entry in spec["components"] if entry["label"]==args.component)
        operator=[fmpz_poly(list(map(int,q))) for q in rows]
    elif args.source=="first":
        operator,_=integer_prolongation(args.component)
    elif args.source=="fifth":
        operator=mellin(fifth_euler_rows())
    else:
        operator=read_recurrence(args.candidate)
    started=perf_counter()
    if not right_divisible(operator,factor):
        raise ArithmeticError("nonzero characteristic-zero Ore right remainder")
    print(f"type {args.component}: {args.source} order {len(operator)-1} exactly divisible "
          f"by the supplied order-20 factor in Q(n)[S], {perf_counter()-started:.2f}s")
