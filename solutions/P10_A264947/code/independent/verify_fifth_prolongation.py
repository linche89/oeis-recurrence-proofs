"""Prove that A264947 has an eventual recurrence of order at most 49.

This supplements verify_restricted_period_kernel.py and the previously
certified order-20 bound for the actual type-31 block. At t=-1/3,
three exact divisions of a fifth Euler prolongation remove three further
type-211 state directions. Nine independent paired kernel directions survive.
"""

import json
from math import gcd, lcm
from pathlib import Path

import numpy as np
from flint import fmpq, fmpq_mat, fmpq_poly, fmpz, fmpz_mat, fmpz_poly, nmod_mat

from probe_period_gcrd import DATA, fundamental, integer_prolongation, primitive_euler, standard_values
from verify_restricted_period_kernel import ORIGIN, forcing, fundamental_and_forced, polynomials


def fifth_euler_rows():
    """Polynomial coefficients of V in powers of theta, with (t+1/3)^3 V in the left ideal."""
    path = DATA / "combinatorics10" / "orbit211_operator.json"
    original = primitive_euler(json.loads(path.read_text(encoding="utf-8"))["coefficients"])
    t, root = fmpq_poly([0, 1]), fmpq(-1, 3)
    linear = t-root
    basis = [[fmpq_poly(f) for f in original]]
    gains = []
    for _ in range(5):
        previous = basis[-1]
        row = [t*f.derivative()+(previous[i-1] if i else 0)
               for i, f in enumerate(previous)] + [previous[-1]]
        gain = 0
        while True:
            values = fmpq_mat([[(b[i](root) if i < len(b) else 0) for b in basis]+[f(root)]
                               for i, f in enumerate(row)])
            reduced, rank = values.rref()
            if rank == len(basis)+1:
                break
            if rank != len(basis) or any(reduced[i,j] != int(i == j)
                                         for i in range(rank) for j in range(rank)):
                raise ArithmeticError("the preceding local basis is dependent")
            for j, old in enumerate(basis):
                multiplier = reduced[j,rank]
                if multiplier:
                    for i, coeff in enumerate(old):
                        row[i] -= multiplier*coeff
            for i, coeff in enumerate(row):
                row[i], remainder = divmod(coeff, linear)
                if remainder:
                    raise ArithmeticError("inexact local division")
            gain += 1
        gains.append(gain)
        basis.append(row)
    if gains != [0, 0, 0, 0, 3]:
        raise ArithmeticError("unexpected local prolongation gains")
    scale = lcm(*(int(c.q) for f in row for c in f))
    integral = [fmpz_poly([int(c*scale) for c in f]) for f in row]
    content = gcd(*(int(f.content()) for f in integral))
    return [f//content for f in integral]


def mellin(rows):
    """Forward Mellin transform of sum_i rows[i](t) theta^i."""
    n = fmpz_poly([0, 1])
    degree = max(f.degree() for f in rows)
    rec = [sum((int(poly[degree-j])*(n+j)**i for i,poly in enumerate(rows)), 0*n)
           for j in range(degree+1)]
    content = gcd(*(int(pol.content()) for pol in rec))
    return [pol//content for pol in rec]


def check_dimension(first, fifth):
    spec = json.loads((DATA/"global10"/"recurrence_spec.json").read_text(encoding="utf-8"))
    original = next(r["coefficients"] for r in spec["components"] if r["label"] == "211")
    p, length = 1000003, 450
    if len(original) != 146 or not fmpz(p).is_prime() or 450*(p-1)**2 >= 2**63:
        raise ArithmeticError("invalid modular rank setup")
    state = fundamental(standard_values(original, ORIGIN, length-145, p), p)
    constraints = []
    for operator, want in ((first, 122), (fifth, 125)):
        coeffs = [[int(c)%p for c in f] for f in operator]
        values = standard_values(coeffs, ORIGIN, length-len(operator)+1, p)
        constraints.extend(((line @ state[j:j+len(operator)]) % p).tolist()
                           for j, line in enumerate(values))
        if nmod_mat(constraints,p).rank() != want:
            raise ArithmeticError("incorrect constraint rank")
    print("type 211: constraint ranks 122 and 125 in 145 original state coordinates")


def check_survivors(fifth):
    # Multiplication by (t+1/3)^3 on the differential side gives, up to
    # reindexing, an order-three constant-coefficient annihilator of each
    # residual. The first and last coefficients are nonzero.
    count = len(fifth)+2
    path = Path(__file__).resolve().parents[4]/"work"/"p10_explicit"/"rank406_forcings.json"
    modes = json.loads(path.read_text(encoding="utf-8"))
    f, g, h = (forcing(modes[key],count) for key in ("u","v","w"))
    b = fundamental_and_forced(polynomials(DATA/"global10"/"common_211_31_order4.json"),g)
    c = fundamental_and_forced(polynomials(DATA/"combinatorics10"/"common_22_211_order4.json"),h)
    joint = [b[j][:4]+c[j][:4]+[fmpq((-3)**j),f[j]+b[j][4]+c[j][4]] for j in range(count)]
    den = fmpz(lcm(*(int(v.q) for row in joint for v in row)))
    integer = [[v.p*(den//v.q) for v in row] for row in joint]
    residuals = []
    for j in range(3):
        values = [pol(ORIGIN+j) for pol in fifth]
        residuals.append([sum(value*integer[j+i][col] for i,value in enumerate(values))
                          for col in range(10)])
    active = [j for j in range(10) if any(row[j] for row in residuals)]
    if active != [9] or fmpz_mat(residuals).rank() != 1:
        raise ArithmeticError("incorrect residuals on the ten original directions")
    print("type 211: all nine paired modes survive, the mixed tenth residual is nonzero")


if __name__ == "__main__":
    fifth = mellin(fifth_euler_rows())
    if (len(fifth)-1, max(f.degree() for f in fifth)) != (144,14):
        raise ArithmeticError("unexpected fifth-prolongation Mellin dimensions")
    first, _ = integer_prolongation("211")
    check_dimension(first,fifth)
    check_survivors(fifth)
    print("Combined actual order <= 5+20+12+20+1-9 = 49")
