"""Verify that the ten original zero-output directions survive both new recurrences.

Each first-step Euler certificate gives a constant-coefficient annihilator
of the residual of its Mellin recurrence on solutions of the original
recurrence. Its order equals the degree of the Euler divisor g, and both
end coefficients are nonzero. Test every required initial residual over Q
on an integer ray where all defining recurrences propagate both ways.
"""

import json
from math import lcm
from pathlib import Path

from flint import fmpq, fmpz, fmpz_poly

from probe_period_gcrd import DATA, integer_prolongation


ORIGIN = 1000
T = fmpz_poly([0, 1])


def polynomials(path):
    return [fmpz_poly(row) for row in json.loads(path.read_text(encoding="utf-8"))["coefficients"]]


def forcing(entry, count):
    numerator = fmpz_poly(entry["numerator_low_to_high"])
    denominator = T**0
    for h in range(entry["denominator_length"]):
        if ORIGIN + entry["denominator_start"] + h <= 0:
            raise ValueError("forcing denominator has a zero on the propagation ray")
        denominator *= T + entry["denominator_start"] + h
    # All geometric forcings share the same harmless constant (-3)^(-ORIGIN).
    return [fmpq((-3)**j * numerator(ORIGIN+j), denominator(ORIGIN+j)) for j in range(count)]


def fundamental_and_forced(factor, force):
    s = len(factor)-1
    if any(x >= ORIGIN for endpoint in (factor[0], factor[-1]) for x, _ in endpoint.roots()):
        raise ValueError("singular endpoint on the propagation ray")
    values = [[fmpq(int(i == j)) for j in range(s+1)] for i in range(s)]
    for i in range(len(force)-s):
        evaluated = [b(ORIGIN+i) for b in factor]
        values.append([((force[i] if col == s else 0) -
                       sum(evaluated[h]*values[i+h][col] for h in range(s))) / evaluated[-1]
                       for col in range(s+1)])
    return values


def check_residuals(label, recurrence, divisor, states):
    # A single integer denominator for the finite set of states avoids
    # computing a rational gcd at every term of every dot product.
    den = fmpz(lcm(*(int(v.q) for row in states for v in row)))
    integer = [[v.p*(den//v.q) for v in row] for row in states]
    for j in range(divisor.degree()):
        values = [a(ORIGIN+j) for a in recurrence]
        for col in range(len(states[0])):
            if sum(a*integer[j+h][col] for h, a in enumerate(values)):
                raise ArithmeticError(f"nonzero {label} residual at {ORIGIN+j}, mode {col}")
    if not divisor[0] or not divisor.leading_coefficient():
        raise ArithmeticError("constant-coefficient propagation must be invertible")
    print(f"type {label}: {divisor.degree()} consecutive zero residuals on "
          f"{len(states[0])} exact forward directions", flush=True)


def main():
    pairs = {label: integer_prolongation(label) for label in ("31", "211")}
    count = max(len(op)+divisor.degree()-1 for op, divisor in pairs.values())
    old_data = (Path(__file__).resolve().parents[4] / "work" / "p10_explicit" /
                "rank406_forcings.json")
    definition = json.loads(old_data.read_text(encoding="utf-8"))
    f, g, h = (forcing(definition[key], count) for key in ("u", "v", "w"))
    b = fundamental_and_forced(polynomials(DATA/"global10"/"common_211_31_order4.json"), g)
    c = fundamental_and_forced(polynomials(DATA/"combinatorics10"/"common_22_211_order4.json"), h)
    # Only the four B modes and the forced b appear in the 31 coordinate.
    check_residuals("31", *pairs["31"], b)
    # The 211 coordinates of the ten vectors are the two sets of four
    # paired modes, the geometric mode and -(f+b+c). Individual signs
    # are immaterial because each column is separately tested for zero.
    joint = [b[j][:4] + c[j][:4] + [fmpq((-3)**j), f[j]+b[j][4]+c[j][4]]
             for j in range(count)]
    check_residuals("211", *pairs["211"], joint)


if __name__ == "__main__":
    main()
