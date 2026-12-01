"""Certify the characteristic-zero order of the common left multiple as 406.

Run with Python, numpy and python-flint:
    python work/p10_explicit/verify406_char0.py

Let B be the packaged order-four common right factor of L31 and L211.
Let C be the packaged order-four common right factor of L22 and L211.
Write H_iB, H_iC for the respective left quotients. The accompanying
certificate supplies rational functions u,v,w in Q(n). Put
f=(-3)^n u, g=(-3)^n v and h=(-3)^n w. This script proves symbolically

    L4 f = H_31B g = H_22C h = 0,
    L211 f + H_211B g + H_211C h = 0.

For the generic window starting at n, factor out the common scalar
(-3)^n. Shift j of f then means (-3)^j u(n+j), an element of Q(n).
Construct b,c forward with four zero initial coordinates each, requiring
B b = g and C c = h. The shifted leading coefficients of B and C are
nonzero in Q(n), so this construction exists over Q(n) to any finite
window length. The identities above now give a tuple of component
solutions (f,b,c,-f-b-c,0), in the order (4,31,22,211,1111), whose sum
vanishes at every shift. Its type-4 coordinate is nonzero.

Nine independent generic kernel vectors with zero type-4 coordinates
come from pairing any of the four basis solutions of B between types
31 and 211, four basis solutions of C between types 22 and 211, and
(-3)^n between 1111 and 211. Independence follows by projecting onto
31,22,1111. Thus the 416 input coordinates have generic output rank
at most 406. The final finite-field computation finds rank 406 in the
first 406 rows at a regular specialization, which proves the reverse
inequality over Q(n). This argument concerns the common left multiple
of the five input operators.
"""

import json
import math
from pathlib import Path

import flint

import core


Poly = flint.fmpq_poly
X = Poly([0, 1])
ONE = Poly([1])
ZERO = (Poly([]), ONE)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reduced(numerator, denominator):
    require(bool(denominator), "Zero polynomial denominator")
    if not numerator:
        return ZERO
    factor = numerator.gcd(denominator) * denominator.leading_coefficient()
    return numerator // factor, denominator // factor


def add(left, right):
    a, b = left
    c, d = right
    if not a:
        return right
    if not c:
        return left
    if b == d:
        return reduced(a + c, b)
    return reduced(a*d + c*b, b*d)


def shifted_mode(mode, shift):
    a, b = mode
    return (-3)**shift * a(X + shift), b(X + shift)


def apply_operator(operator, mode):
    result = ZERO
    for j, row in enumerate(operator):
        a, b = shifted_mode(mode, j)
        result = add(result, reduced(Poly(row) * a, b))
    return result


def apply_left_quotient(operator, factor, mode):
    """Divide operator by factor on the right and apply the quotient to mode."""
    rows = [(Poly(row), ONE) for row in operator]
    factors = [Poly(row) for row in factor]
    order = len(factors) - 1
    result = ZERO
    for j in reversed(range(len(rows) - order)):
        shifted = [row(X + j) for row in factors]
        a, b = rows[j+order]
        a, b = reduced(a, b * shifted[-1])
        for k in range(order):
            rows[j+k] = add(rows[j+k], reduced(-a * shifted[k], b))
        u, v = shifted_mode(mode, j)
        result = add(result, reduced(a*u, b*v))
    require(all(not numerator for numerator, _ in rows[:order]), "Nonzero Ore remainder")
    return result


def load_modes():
    path = Path(__file__).with_name("rank406_forcings.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    modes = []
    for name in ("u", "v", "w"):
        entry = data[name]
        start = entry["denominator_start"]
        length = entry["denominator_length"]
        denominator = math.prod((X+j for j in range(start, start+length)), start=ONE)
        modes.append(reduced(Poly(entry["numerator_low_to_high"]), denominator))
    return modes


def main():
    root = core.BASE.parents[1]
    path_b = root / "global10/common_211_31_order4.json"
    path_c = root / "combinatorics10/common_22_211_order4.json"
    B = json.loads(path_b.read_text(encoding="utf-8"))["coefficients"]
    C = json.loads(path_c.read_text(encoding="utf-8"))["coefficients"]
    ops = dict(core.COMPS)
    require(len(B) == len(C) == 5 and sum(core.ORDERS) == 416, "Unexpected orders")
    u, v, w = load_modes()
    require(bool(u[0]), "Trivial type-4 projection")
    require(not apply_operator(ops["4"], u)[0], "L4 f is nonzero")
    require(not apply_left_quotient(ops["31"], B, v)[0], "H_31B g is nonzero")
    require(not apply_left_quotient(ops["22"], C, w)[0], "H_22C h is nonzero")
    total = add(apply_left_quotient(ops["211"], B, v),
                apply_left_quotient(ops["211"], C, w))
    require(not add(total, apply_operator(ops["211"], u))[0], "Type-211 compatibility failed")
    for label in ("211", "1111"):
        require(not apply_operator(ops[label], (ONE, ONE))[0], "Geometric mode failed")
    print("PASS four Ore divisions, four rational forcing identities, geometric mode")

    p = 134217689
    require(flint.fmpz(p).is_prime(), "Composite witness modulus")
    require(406 * (p-1)**2 < 2**63, "Rank-witness arithmetic may overflow")
    window = core.window_matrix(1000, p, L=406)
    require(window is not None, "Singular specialization")
    require(core.to_nmod(window, p).rank() == 406, "Rank witness failed")
    require([label for label, _ in core.COMPS] == ["4", "31", "22", "211", "1111"],
            "Unexpected column-block order for the scalar cofactor witness")
    omitted = {269, *range(407, 416)}
    selected = [j for j in range(416) if j not in omitted]
    determinant = int(core.to_nmod(window[:, selected].copy(), p).det())
    require(determinant == 103374096, "Incorrect leading cofactor witness")
    print("PASS first 406 rows have rank 406 at n=1000 modulo 134217689")
    print("PASS specified order-406 leading cofactor in unscaled window:", determinant)
    print("Certified order of the five-component LCLM over Q(n): 406")


if __name__ == "__main__":
    main()
