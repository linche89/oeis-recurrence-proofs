"""Certify smaller recurrence orders for the actual type-31 and type-211 periods.

Run python desingularize_period.py with python-flint. All divisibilities below
are exact over the integers. The differential inputs act on the relative
forms. A differential left multiple with polynomial Euler coefficients of
t-degree <=w yields a Mellin recurrence of shift order <=w. The final
refinement uses the original shift operators and their separately certified
order-406 common LCLM.
"""

import json
from math import gcd
from pathlib import Path

from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly


DATA = Path(__file__).resolve().parents[2] / "certificates" / "research" / "continuation_10_14"
T = fmpz_poly([0, 1])
ONE = fmpz_poly([1])
ZERO = fmpz_poly([])


def primitive_euler(coefficients):
    """Replace t^k d^k/dt^k by theta(theta-1)...(theta-k+1), theta=t d/dt."""
    order = len(coefficients) - 1
    rows = [ZERO] * (order + 1)
    falling = ONE
    for k, coeffs in enumerate(coefficients):
        # Work after left multiplication of the original operator by t^order.
        term = T**(order-k) * fmpz_poly(list(map(int, coeffs)))
        for j, c in enumerate(falling):
            rows[j] += c * term
        falling = falling * (T-k)
    common = rows[-1]
    for row in rows:
        common = common.gcd(row)
    return [row // common for row in rows]


def certificate(label, directory, expected):
    original = json.loads((DATA / directory / f"orbit{label}_operator.json").read_text(encoding="utf-8"))
    rows = primitive_euler(original["coefficients"])
    order, degree = len(rows)-1, max(p.degree() for p in rows)
    # Replaying the original Mellin change fixes the t-coordinate and shift convention.
    path = DATA / directory / f"orbit{label}_recurrence_order{degree}.json"
    old_shift = json.loads(path.read_text(encoding="utf-8"))["coefficients"]
    mellin = [sum((int(row[degree-j])*(T+j)**i for i,row in enumerate(rows)), ZERO)
              for j in range(degree+1)]
    content = gcd(*(int(row.content()) for row in mellin))
    if [list(map(int, row//content)) for row in mellin] != [list(map(int, row)) for row in old_shift]:
        raise ArithmeticError(f"Original Mellin coefficients differ for type {label}")
    # Include the leading column of theta L and pad L on the right.
    theta_rows = [T*p.derivative() + (rows[j-1] if j else ZERO)
                  for j, p in enumerate(rows)] + [rows[-1]]
    factor = rows[-1]
    rows = rows + [ZERO]
    for i in range(len(rows)):
        for j in range(i):
            minor = theta_rows[j]*rows[i] - rows[j]*theta_rows[i]
            factor = factor.gcd(minor)
    factor = factor // factor.content()
    g = factor.degree()
    if (order, degree, g) != expected or not factor[0]:
        raise ArithmeticError(f"Unexpected dimensions or determinantal divisor for type {label}")
    pivot = next(j for j, row in enumerate(rows) if row.gcd(factor).degree() == 0)
    for j in range(len(rows)):
        minor = theta_rows[j]*rows[pivot] - rows[j]*theta_rows[pivot]
        if (minor // factor)*factor != minor:
            raise ArithmeticError(f"Minor {j} does not vanish modulo the factor for type {label}")

    # In Q[t]/f the pivot is a unit, so some c in Q[t] gives
    # B=(theta-c)L/f polynomial. The following estimates only use existence.
    # a,b of degrees <=g//2 provide 2(g//2+1)>g free coefficients for
    # a*c+b=0 mod f, giving a nonzero order-(order+1) product.
    first_order = degree + g//2 - g
    # Supply k+1 polynomial rows L,B,theta B,...,theta^(k-1)B.
    # They arise by a triangular transformation of determinant f^(-k)
    # from L,theta L,...,theta^k L, each of t-degree at most degree.
    # Row reduction therefore has minimum t-degree <=degree-g+floor(g/(k+1)).
    k = g
    reduced_order = degree-g
    print(f"type {label}: theta order {order}, t-degree {degree}, "
          f"factor degree {g}, unit column {pivot}, {len(rows)} exact minor checks")
    print(f"  first-order multiplier: shift order <= {first_order}, n-degree <= {order+1}")
    print(f"  {k+1} polynomial rows: shift order <= {reduced_order}, n-degree <= {order+k}")
    return reduced_order


def large_top_factor(label, directory, shift_order, expected_degree, prime):
    """Certify a high-degree irreducible factor of the original recurrence symbol."""
    path = DATA / directory / f"orbit{label}_recurrence_order{shift_order}.json"
    coeffs = json.loads(path.read_text(encoding="utf-8"))["coefficients"]
    degree = max(map(len, coeffs))-1
    top = fmpz_poly([int(row[degree]) if len(row) > degree else 0 for row in coeffs])
    factor = max(top.factor()[1], key=lambda pair: pair[0].degree())[0]
    residue = fmpz_mod_poly_ctx(prime)(list(map(int, factor)))
    if (not fmpz(prime).is_prime() or residue.degree() != expected_degree
            or factor.degree() != expected_degree or top % factor
            or not residue.is_irreducible()):
        raise ArithmeticError(f"Top-symbol irreducibility witness failed for type {label}")
    print(f"type {label}: primitive factor of the top shift symbol has degree "
          f"{expected_degree} and stays irreducible modulo {prime}.")
    return expected_degree


def main():
    r31 = certificate("31", "spectral31", (16, 253, 233))
    r211 = certificate("211", "combinatorics10", (9, 145, 122))
    initial_bound = 5+r31+12+r211+1
    print(f"Combined actual recurrence order <= {initial_bound}.")
    large = (large_top_factor("31", "spectral31", 253, 231, 263),
             large_top_factor("211", "combinatorics10", 145, 121, 739))
    if initial_bound >= min(large) or large[0] == large[1]:
        raise ArithmeticError("The factors do not give the stated order refinement")
    # The separately certified order-406 common LCLM equals U M_a over Q(n)[S].
    # Top symbols multiply, and the symbol of M_a has degree <= initial_bound.
    print(f"With the order-406 common LCLM certificate: actual minimal order <= {406-sum(large)}.")


if __name__ == "__main__":
    main()
