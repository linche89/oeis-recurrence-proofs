"""Verify short-window observability for the compact 31/211 systems over Q.

Run from any directory. For example:

    python verify_compact_prefix_windows.py --order 71 --degree 56 --rank-bound 40
    python verify_compact_prefix_windows.py --order 41 --degree 844 --rank-bound 37 \
        --p41-factors --right-factor actual41_primitive.json.gz --adjacent-factor

For an integer candidate P of order <=r and degree <=d, assume that it
annihilates the 4 and geometric components and that the generic combined
22/31/211 image under P has rank q<=Q. The certificate below then implies
that K+Q consecutive zeros of P a from n=4 suffice, where

    K=31*(r+Q)-154+Q*d.

These are assumptions on the candidate, not outputs of this verifier. The
corresponding exact scalar prefix and n=1,2,3 are separate checks.

Proof. Use a fixed width w=r+Q for all three component windows. For 22,
31,211 the polynomial modules of valid moment relations have ranks w-s,
where s=12,20,20, and row-degree sums bounded by 6w-24,16w-87,9w-43
respectively (the proved adjacent-factor and Euler prolongation bounds).
The Euler rows for these bounds arise from polynomial left operations on
the indicated prolongations, which Mellin conversion sends to shifts and
polynomials in n. The first prolongation built with an integral pivot
a_h differs from a_h times the normalized first prolongation by an old
multiple. Its normalized residual is killed by g(S^-1) on old states;
gcd(a_h,g)=1, so imposing the pivot form kills that normalized residual
too. There are polynomial bases giving these bounds. Form a block diagonal of
the three bases and append the first q shifted copies of the component-sum
observable P. Over Q(n) they raise the rank by q, by shift invariance of
the restricted state system. A nonzero full-row-rank minor has degree at
most 31w-154+qd <= K, so is nonzero at one of n=4,...,4+K. At this n,
all three polynomial bases have full row rank.

For the two restricted components the divisors cleared in their respective
Euler prolongations give constant-coefficient recurrences on the residuals
of the old solution space, with nonzero first and last coefficients. Thus
vanishing of the full-g first residual at e consecutive points (e=233 or
122), and for 211 also of the fifth residual at 3 points, describes a
shift-invariant restricted subspace in the old regular state system. Its
annihilating rows have rank 233 and 125, respectively, at n=4 and at each
later integer. Indeed the original state transitions are invertible, and
the constant recurrences propagate vanishing in both directions. The
finite-field dimensions tested at n=4 reach the characteristic-zero
bounds; unit minors allow the modular kernels there to lift, and the
subsequent state transitions have unit denominators over the tested range.

At each potential good origin this program verifies that the projections
of those lifted spaces to the w output coordinates have full dimensions
20 and 20. The unrestricted type-22 state has its 12 starting coordinates
in its own window. At the good origin, the window image for each component
therefore equals the kernel of its short polynomial relation matrix: it is
contained in that kernel and their dimensions agree. Consequently the first
q residual observations attain rank q in the genuine restricted old state
space. For any later observation, augment the original-state restrictions
by these q+1 observations. The generic rank is at most 233+125+q, and all
entries are regular at the origin (only original, regular transitions are
used). The same rank bound holds after specialization. Every later
observation thus lies in the span of the first q and the restrictions, so
q consecutive zero residuals from this origin imply vanishing forever.
The regular-tail lemma for the original system transfers back to n=4.

With --adjacent-factor the candidate equals the supplied polynomial P.
The two neighboring padded P rows are proportional modulo a polynomial G:
there is a unit pivot in the first row modulo G and all its two-column
minors against the second row vanish modulo G. For i=q-1,...,1 replace
row i by (row i - c(n+i-1) row i-1)/G(n+i-1), using the polynomial
multiplier c guaranteed by the unit pivot over Q[n]/G. Descending i keeps
the previous row unchanged. The transformed rows are polynomial and the
triangular transformation divides each mixed maximal minor by the product
of the q-1 shifted factors. The degree bound accordingly drops by
(q-1)*deg(G). Where G has no zeros throughout the required shift range,
the transformed rows and the first q observations have the same span.
The endpoint divisibility G(n) | head(P)(n+1), checked in the code,
reduces that last condition to the finite head check. Since deg(G)<=d,
the adjusted degree bound remains nondecreasing in q, including q=0.
"""

import argparse
import json
import sys
from pathlib import Path

import numpy as np
from flint import fmpz, fmpz_mod_poly_ctx, nmod_mat

from probe_period_gcrd import (
    DATA, compact_window, euler_pair, fundamental, integer_prolongation, standard_values,
)
from verify_fifth_prolongation import fifth_euler_rows, mellin


START = 4


def check_known_kernel(prime):
    # B and K4 lie in the compact triple output and are killed by the
    # recovered P41 (checked independently by verify_residual22.py).
    sys.path.insert(0, str(Path(__file__).resolve().parents[4]/"work"/"p10_explicit"))
    from verify_residual22 import K4
    source = json.loads((DATA/"global10"/"common_211_31_order4.json").read_text())
    frames = [fundamental(standard_values(op, START, 6, prime), prime)
              for op in (source["coefficients"], K4)]
    rank = nmod_mat(np.column_stack(frames).tolist(), prime).rank()
    if rank < 7:
        raise ArithmeticError("failed to certify at least seven independent kernel outputs")
    print(f"B and K4 combined rank >= {rank}, triple-residual rank <= {44-rank}", flush=True)


def adjacent_divisor(operator):
    from verify_euler_candidate import T, ZERO
    old = operator + [ZERO]
    new = [ZERO] + [f(T+1) for f in operator]
    divisor = old[0].gcd(new[-1])
    divisor //= divisor.content()
    pivot = next((i for i,f in enumerate(old) if divisor.gcd(f).degree() == 0), None)
    if pivot is None:
        raise ArithmeticError("no polynomial unit pivot for the adjacent endpoint divisor")
    for a,b in zip(old, new):
        minor = old[pivot]*b - new[pivot]*a
        _, remainder = divmod(minor, divisor)
        if remainder:
            raise ArithmeticError("the adjacent endpoint divisor does not divide the row minors")
    print(f"adjacent divisor: degree {divisor.degree()}, unit column {pivot}", flush=True)
    return divisor


def check_windows(order, degree, rank_bound, prime, right_factor=None, adjacent=False):
    width = order + rank_bound
    if width < 20 or order < 0 or degree < 0 or not 1 <= rank_bound <= 52:
        raise ValueError("need r,d>=0, 1<=Q<=52 and r+Q>=20")
    if not 3 < prime < 2**31 or not fmpz(prime).is_prime():
        raise ValueError("choose a prime between 3 and 2^31")
    degree_bound = 31*width - 154 + rank_bound*degree
    factor = None
    if right_factor is not None:
        from verify_euler_candidate import read_recurrence
        factor = read_recurrence(right_factor)
    if adjacent:
        if factor is None or len(factor)-1 != order or max(f.degree() for f in factor) != degree:
            raise ValueError("--adjacent-factor requires the actual candidate with matching order and degree")
        divisor = adjacent_divisor(factor)
        degree_bound -= (rank_bound-1)*divisor.degree()
    length = degree_bound + width
    for label in ("31", "211"):
        original, _ = euler_pair(label, prime)
        first, divisor = integer_prolongation(label)
        if not int(divisor[0]) % prime or not int(divisor.leading_coefficient()) % prime:
            raise ValueError(f"type {label} first residual loses a recurrence endpoint")
        constraints = [first]
        if label == "211":
            constraints.append(mellin(fifth_euler_rows()))
        entries = [[list(map(int, poly)) for poly in rows] for rows in constraints]
        states = compact_window(original, entries, START, length, prime, 20)
        wide = 0
        for k in range(degree_bound+1):
            if nmod_mat(states[k:k+20].tolist(), prime).rank() == 20:
                continue
            # The first 20 observations may be singular even when width suffices.
            if nmod_mat(states[k:k+width].tolist(), prime).rank() != 20:
                raise ArithmeticError(f"type {label} projection failed at n={START+k}")
            wide += 1
        print(f"type {label}: all {degree_bound+1} windows rank 20; "
              f"{wide} windows needed more than 20 rows", flush=True)
    spec = json.loads((DATA/"global10"/"recurrence_spec.json").read_text())
    old22 = next(row["coefficients"] for row in spec["components"] if row["label"] == "22")
    endpoints = standard_values([old22[0], old22[-1]], START, length, prime)
    if not np.all(endpoints):
        raise ArithmeticError("type 22 endpoint is not a unit throughout the window")
    last_residual = START + degree_bound + rank_bound - 1
    if factor is not None:
        factor_order = len(factor)-1
        if factor_order > order:
            raise ValueError("the right factor exceeds the proposed width")
        head = factor[-1]
        points = list(range(START, last_residual+order-factor_order+1))
        ctx = fmpz_mod_poly_ctx(prime)
        values = ctx(list(head)).multipoint_evaluate(points)
        if any(not v and not head(n) for v,n in zip(values, points)):
            raise ArithmeticError("the given right factor has a head zero in the required interval")
        print(f"right factor order {factor_order}: head nonzero at n={points[0]}..{points[-1]}")
    print(f"K={degree_bound}, Q={rank_bound}, r={order}, d={degree}, prime={prime}")
    print(f"Sufficient exact residual interval: n={START}..{last_residual}; "
          f"last scalar term needed a({last_residual+order}).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.split("Proof.")[0])
    parser.add_argument("--order", type=int, required=True)
    parser.add_argument("--degree", type=int, required=True)
    parser.add_argument("--rank-bound", type=int, required=True)
    parser.add_argument("--prime", type=int, default=998244353)
    parser.add_argument("--p41-factors", action="store_true",
                        help="also check the seven known common kernel directions for P41 left multiples")
    parser.add_argument("--right-factor", type=Path,
                        help="confirm the head is regular where zero residuals transfer to left multiples")
    parser.add_argument("--adjacent-factor", action="store_true",
                        help="prove and use the neighboring row factor for the supplied candidate itself")
    args = parser.parse_args()
    if args.p41_factors:
        check_known_kernel(args.prime)
    check_windows(args.order, args.degree, args.rank_bound, args.prime, args.right_factor, args.adjacent_factor)
