"""Exact initial spectral periods for the chamber |w1| >> |w2| >> |w3| >> |w4|.

Run python verify_component_values.py with python-flint installed.
Coordinates x=w2/w1, y=w3/w2, z=w4/w3 are small simultaneously.
By homogeneity the balanced constant term of a degree-4n rational trace is
the coefficient of x^(3n) y^(2n) z^n after setting w=(1,x,xy,xyz).
"""

import json
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path

from flint import fmpz_mpoly_ctx, fmpz_poly


def coefficient_quotients(numerators, denominator, target):
    """Read the target coefficient in multiple Taylor series with one unit denominator."""
    coeffs = {k: int(v) for k, v in denominator.to_dict().items()}
    constant = coeffs.pop((0, 0, 0))
    if constant != 256:
        raise ArithmeticError("unexpected square discriminant unit")
    tail = [(k, v) for k, v in coeffs.items() if all(a <= b for a, b in zip(k, target))]
    inverse = {}
    for i, j, k in product(*(range(t+1) for t in target)):
        value = int((i, j, k) == (0, 0, 0))
        for (a, b, c), weight in tail:
            if a <= i and b <= j and c <= k:
                value -= weight * inverse[i-a, j-b, k-c]
        inverse[i, j, k] = Fraction(value, constant)
    result = []
    for numerator in numerators:
        value = sum(int(v) * inverse[target[0]-i, target[1]-j, target[2]-k]
                    for (i, j, k), v in numerator.to_dict().items()
                    if i <= target[0] and j <= target[1] and k <= target[2])
        result.append(Fraction(value, 24))
    return tuple(result)


def component_values(n):
    ring = fmpz_mpoly_ctx.get(("x", "y", "z", "T", "u"))
    x, y, z, T, u = ring.gens()
    weights = (x**0, x, x*y, x*y*z)
    A, E, F, G = (sum(prod(s) for s in combinations(weights, k)) for k in range(1, 5))
    p = u**4 - E*u**2 - 2*F*u - 3*G
    # The four numbers b_i lambda_i^n are g(lambda_i)/p'(lambda_i).
    g = u**(n-1) * (A*u**3 + 2*E*u**2 + 3*F*u + 4*G)
    coefficients = p.resultant(T*p.derivative(4)-g, 4).to_dict()
    ring3 = fmpz_mpoly_ctx.get(("x", "y", "z"))
    # res = D (T^4-e1*T^3+e2*T^2-e3*T+e4), with D=disc(p).
    D, first, second, third, fourth = (
        ring3.from_dict({(i, j, k): (-1)**h * int(v)
                         for (i, j, k, power, _), v in coefficients.items() if power == 4-h})
        for h in range(5))
    e1, remainder = divmod(first, D)
    if remainder:
        raise ArithmeticError("the one-row word polynomial did not divide exactly")
    x, y, z = ring3.gens()
    unit, remainder = divmod(D, x**7*y**2)
    if remainder or unit.to_dict().get((0, 0, 0)) != 16:
        raise ArithmeticError("unexpected discriminant monomial or constant")
    # Numerators of the indicated elementary symmetric monomials over D^2.
    e1_4 = e1**4 * D**2
    e1_2_e2 = e1**2 * second * D
    e2_2 = second**2
    e1_e3 = e1 * third * D
    e4 = fourth * D
    numerators = (e1_4-4*e1_2_e2+2*e2_2+4*e1_e3-4*e4,
                  4*(e1_2_e2-2*e2_2-e1_e3+4*e4),
                  6*(e2_2-2*e1_e3+2*e4), 12*(e1_e3-4*e4), 24*e4)
    return coefficient_quotients(numerators, unit**2, (3*n+14, 2*n+4, n))


if __name__ == "__main__":
    expected = {
        1: ("63/8", "-21/2", "9/4", "3/2", "-1/8"),
        2: ("2997/16", "-333/4", "621/16", "-333/4", "3/8"),
        4: ("6594153/32", "-15105/8", "834327/32", "-182061/4", "27/8"),
    }
    print("type order: 4, 31, 22, 211, 1111")
    for n, row in expected.items():
        values = component_values(n)
        if values != tuple(map(Fraction, row)):
            raise ArithmeticError(f"component value mismatch at n={n}")
        print(f"n={n}: " + ", ".join(map(str, values)) + f", sum={sum(values)}")
    # A last nonzero term at m forces the trailing polynomial to vanish at m.
    spec = (Path(__file__).resolve().parents[2] / "certificates" / "research" /
            "continuation_10_14" / "global10" / "recurrence_spec.json")
    components = json.loads(spec.read_text(encoding="utf-8"))["components"]
    expected_roots = {"4": [], "31": [1], "22": [3], "211": [1, 3], "1111": []}
    if {entry["label"] for entry in components} != expected_roots.keys():
        raise ArithmeticError("unexpected component list")
    for entry in components:
        trailing = fmpz_poly(list(map(int, entry["coefficients"][0])))
        roots = sorted(int(v) for v, _ in trailing.roots() if v >= 1)
        if roots != expected_roots[entry["label"]]:
            raise ArithmeticError("unexpected positive integer root of trailing coefficient")
    print("All five components have a nonzero fourth term and no possible last term at m >= 4.")
