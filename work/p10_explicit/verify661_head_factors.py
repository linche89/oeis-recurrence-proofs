"""Prove 32 necessary head-factor degrees for common multiples over Q.

For a terminal absolute index t and m=t-661, use the indeterminate tau
to put n=m+tau in the multiple. We build component solutions whose sum
is zero modulo tau^e up to the penultimate entry and is a unit at the
terminal entry. Evaluating the multiple proves (n-m)^e divides its head.
All linear algebra is over Q using exact integer matrices. This test uses
only the five component recurrences, independently of the modular scalar
operators and of any reconstructed integer candidate.

Use --all-orders to certify regular backward propagation on the entire
arithmetic ray. The same terminal times then give roots t-r for every
order r, with multiplicities supplied by the jet order.
"""

import argparse
import json
from fractions import Fraction
from math import lcm
from pathlib import Path

from flint import fmpq, fmpq_poly, fmpz_mat


SPEC = (Path(__file__).resolve().parents[2] / "solutions/P10_A264947"
        / "certificates/research/continuation_10_14/global10/recurrence_spec.json")
ORDER = 661
FIRST, LAST = -7, 11
ANCHOR = {"4": 1, "31": 5, "22": 1, "211": 2, "1111": 0}


def component_jet_basis(operator, anchor, offset, e, all_orders=False):
    """Construct possible jets of a single solution zero left of FIRST+offset.

    Impose the recurrence on all terminal entries FIRST+offset,...,LAST+offset,
    with the earlier entries set to zero. An arbitrary solution of this
    truncated system lifts on the required finite window. Prescribe the
    jets, lifting them as polynomials, on the s entries ending at anchor+offset
    (also prescribe zero for entries left of FIRST+offset in this state).
    Propagate in Q(tau) backwards by the trailing coefficient, forwards by
    the leading coefficient. The checks below ensure all these divisions
    are by units at tau=0. By uniqueness modulo tau^e, this reproduces
    the prescribed jets, including all the earlier zero entries. Equations
    with terminal entry left of FIRST+offset have both sides zero modulo tau^e.
    """
    s = len(operator) - 1
    if all_orders:
        # roots() on Q[t] returns every rational root, with multiplicity.
        # A backward singularity on the ray would yield an integer root of
        # b_0(n+offset) at n <= anchor-s.
        nvar = fmpq_poly([0, 1])
        for root, _ in operator[0](nvar + offset).roots():
            if root.denominator == 1 and root <= anchor - s:
                raise ValueError("Backward propagation has a singularity on the ray")
    else:
        for n in range(FIRST - ORDER, anchor - s + 1):
            if not operator[0](n + offset):
                raise ValueError("Backward propagation has a singularity")
    for n in range(anchor + 1 - s, LAST - s + 1):
        if not operator[s](n + offset):
            raise ValueError("Forward propagation has a singularity")

    width = LAST - FIRST + 1
    matrix = fmpz_mat(width * e, width * e)
    for i in range(width):
        origin = FIRST + i - s + offset
        entries = []
        for z in range(max(0, i - s), i + 1):
            poly = operator[s + z - i]
            for h in range(e):
                if h:
                    poly = poly.derivative() / h
                entries.append((z, h, poly(origin)))
        denominator = lcm(*(int(value.denominator) for _, _, value in entries))
        for z, h, value in entries:
            coefficient = int(denominator * value)
            for j in range(h, e):
                matrix[i * e + j, z * e + j - h] = coefficient

    basis, dim = matrix.nullspace()
    return [[basis[i, j] for i in range(matrix.nrows())] for j in range(dim)]


def detected_times(operators, offset, e, all_orders=False):
    columns = []
    for label, operator in operators.items():
        columns.extend(component_jet_basis(operator, ANCHOR[label], offset, e, all_orders))
    if not columns:
        return []
    sums = fmpz_mat(columns).transpose()
    earlier = []
    times = []
    for i, t in enumerate(range(FIRST, LAST + 1)):
        current = [[sums[i * e + j, c] for c in range(sums.ncols())]
                   for j in range(e)]
        rank = fmpz_mat(earlier).rank() if earlier else 0
        # Rank gain means some rational tuple annihilates all earlier jet
        # functionals and has a nonzero constant term in the current sum.
        if fmpz_mat(earlier + current[:1]).rank() > rank:
            times.append(Fraction(t) + Fraction(int(offset.numerator), int(offset.denominator)))
        earlier.extend(current)
    return times


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-orders", action="store_true")
    args = parser.parse_args()
    records = json.loads(SPEC.read_text(encoding="utf-8"))["components"]
    operators = {record["label"]: [fmpq_poly(list(map(int, p))) for p in record["coefficients"]]
                 for record in records}
    if set(operators) != set(ANCHOR):
        raise ValueError("Unexpected components")
    expected = {
        (0, 1): [t for t in range(-7, 12) if t != -1],
        (0, 2): [-3, 0, 1, 2, 3, 4, 5],
        (0, 3): [0, 1, 2, 3, 4],
        (1, 1): [Fraction(-3, 2), Fraction(-1, 2)],
    }
    for (half, e), want in expected.items():
        times = detected_times(operators, fmpq(half, 2), e, args.all_orders)
        if times != want:
            raise ValueError(f"Unexpected terminal times {times!r}")
        print(f"power {e}, terminal times: " + ", ".join(map(str, times)))
    target = "r for every order r" if args.all_orders else "661"
    print(f"Certified 32 degrees of head factors, with roots terminal_time - {target}.")


if __name__ == "__main__":
    main()
