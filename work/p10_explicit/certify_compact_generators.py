"""Bound heights and prove the degrees of the primitive order-20 factors.

Run from any directory with python-flint and numpy:

    python certify_compact_generators.py
    python certify_compact_generators.py --scalar52

The characteristic-zero inputs are the established compact ranks 20 and 20
and Euler-box existence at (shift width, theta degree) = (20,249), (20,146).
For 31 the determinant degree bound at Euler prolongation k=233 is 20(k+1)+233;
for 211 at k=137 it is 20(k+1)+137. All rows in these constructions annihilate
the compact state space (the primitive first row follows by Bezout from the
stored first prolongation and original operator). The modular tests below
pin down the degrees of those characteristic-zero primitive generators.
"""

import argparse
import json
from pathlib import Path

import numpy as np
from flint import fmpz_poly, nmod_poly

from export_period_mod import fit, load_input, mellin, verify
from probe_period_gcrd import DATA, integer_prolongation
from verify_fifth_prolongation import fifth_euler_rows, mellin as integer_mellin


HERE = Path(__file__).resolve().parent
WITNESS_PRIME = 134217689
DEGREES = {"31": 249, "211": 146}


def degree_certificate(label):
    p = WITNESS_PRIME
    degree = DEGREES[label]
    ordinary, width, factor = load_input(label, p)
    count = {"31": 424, "211": 550}[label]
    euler = fit(ordinary, 2, 20, degree, p, count, expected_nullity=1)
    verify(euler, ordinary, factor.degree(), width, 3, p)
    modular, _ = mellin(euler, p)
    archive = HERE / f"period{label}_r20_p{p}.npz"
    with np.load(archive, allow_pickle=False) as data:
        if str(data["component"]) != label or int(data["p"]) != p or not np.array_equal(data["P"], modular):
            raise ArithmeticError("order-20 export differs from the unique fitted row")
    polynomials = [nmod_poly(coeffs.tolist(), p) for coeffs in modular]
    common = polynomials[-1]
    for q in polynomials:
        common = common.gcd(q)
    if not common.is_one() or max(f.degree() for f in polynomials) != degree:
        raise ArithmeticError("need primitive modular row of the full predicted degree")
    # A nonzero primitive integral Euler row in the proven box reduces to the
    # unique modular line. The Mellin map is integral and unimodular on a
    # fixed box. Its shift row attains the full degree modulo p and hence over
    # Q. A positive-degree common factor could not disappear modulo p: neither
    # factor of a coordinate attaining the full degree can lose degree.
    print(f"type={label} primitive order=20 n-degree={degree}", flush=True)


def height_certificate(label):
    components = json.loads((DATA / "global10/recurrence_spec.json").read_text(encoding="utf-8"))["components"]
    original = next(source["coefficients"] for source in components if source["label"] == label)
    old = [fmpz_poly(list(map(int, row))) for row in original]
    first, _ = integer_prolongation(label)
    operators = [old, first]
    first_rank = {"31": 20, "211": 23}[label]
    window = len(old)+len(first)-2-first_rank-1
    if label == "211":
        fifth = integer_mellin(fifth_euler_rows())
        operators.append(fifth)
        if window < first_rank+(len(fifth)-1)-20-1:
            raise ArithmeticError("window too short for the last gcd")
    # At W >= ord(A)+ord(B)-ord(gcrd(A,B))-1 their shifted rows span every
    # multiple of the gcd of width <=W. This follows by counting the single
    # syzygy and its shifts (ord(lclm)=ord(A)+ord(B)-ord(gcrd)).
    # Thus all three operators for 211 give the same window module as G_20.
    # The rank is W+1-20. The columns indexed 21..W are independent. Take
    # shifted rows giving a row basis and append each low column to the high
    # ones: signed maximal minors give coordinates of a common, nonzero
    # polynomial scalar times primitive G (choose the common Laplace sign).
    log_bounds = []
    for operator in operators:
        sums = [0]*(1+max(q.degree() for q in operator))
        for q in operator:
            for j, c in enumerate(q):
                sums[j] += abs(int(c))
        for i in range(window-len(operator)+2):
            # Upper bound for the shifted row l2 norm at every |n|=1.
            log_bounds.append(sum(v*(i+1)**j for j, v in enumerate(sums)).bit_length())
    rank = window+1-20
    # Hadamard on the unit circle bounds each minor's Mahler measure. The
    # common nonzero scalar is integral since G has content one in Z[n].
    # Its Mahler measure >=1. Each degree-d coefficient of G has size at
    # most 2^d times the corresponding coordinate polynomial's Mahler measure.
    bound = sum(sorted(log_bounds, reverse=True)[:rank]) + DEGREES[label]
    if (window, rank, bound) != {"31": (501,482,440535), "211": (285,266,134318)}[label]:
        raise ArithmeticError("unexpected integer height calculation")
    print(f"type={label} determinant_window={window} rank={rank} primitive_height_bits<={bound}", flush=True)


def scalar52():
    for p in (998244353, 1000000007):
        path = HERE / f"actual_candidate_r52_p{p}.npz"
        with np.load(path, allow_pickle=False) as data:
            rows = data["coefficients"]
            if int(data["prime"]) != p or rows.shape != (53,97):
                raise ArithmeticError("unexpected scalar image")
        x = nmod_poly([0,1],p)
        shifted = [nmod_poly(row.tolist(),p)(x-j) for j,row in enumerate(rows)]
        euler = [nmod_poly([int(q[k]) for q in reversed(shifted)],p) for k in range(97)]
        ordinary, width, g = load_input("31",p)
        verify(euler, ordinary, g.degree(), width, 5, p)
        print(f"p={p} scalar (52,96) is exactly Euler-divisible for type 31",flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scalar52", action="store_true", help="verify the two modular scalar images for type 31")
    args = parser.parse_args()
    if args.scalar52:
        scalar52()
    else:
        for component in DEGREES:
            degree_certificate(component)
            height_certificate(component)
