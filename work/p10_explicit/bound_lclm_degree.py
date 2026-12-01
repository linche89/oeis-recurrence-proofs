"""Degree bounds for the primitive characteristic-zero common operator of order 406.

Run after verify406_char0.py and verify406.py. This calculation concerns the
common left multiple of the input operators. It uses their full solution
windows of length 407 and does not identify the minimal annihilator of a(n).
"""

import json

from flint import fmpq_poly, nmod_poly

from verify406_char0 import load_modes
from verify661_local import SPEC, X, endpoint_factor, load_components


ORDER = 406
PRIME = 134217689


def dimension_and_height_bound(operator):
    """Bound the Pluecker height of the span of rows S^j L and its orthogonal."""
    s = len(operator)-1
    m = ORDER-s
    d = max(f.degree() for f in operator)
    a = endpoint_factor(operator, m, X, None)
    if a.degree():
        # v(z)R_t + u(z)R_{t-1} is divisible by a(z), z=n+t.
        # v is a unit modulo a. All maximal minors acquire one shifted
        # factor per t: replace R_t by R_t-c_t R_{t-1}, in descending
        # t, lifting c_t congruent to -u/v mod a(n+t) over Q[n].
        u, v = -operator[s-1], operator[s](X-1)
        if a.gcd(v).degree():
            raise ArithmeticError("noninvertible adjacent row multiplier")
        zero = X*0
        for h in range(-1, s+1):
            left = operator[h+1](X-1) if h < s else zero
            right = operator[h] if h >= 0 else zero
            if (u*left + v*right) % a:
                raise ArithmeticError("adjacent row divisibility failed")
    return s, (m+1)*d - m*a.degree()


def denominator_witness(coefficients):
    """Lower-bound a window's height via its normalized coordinates in F_p(n).

    The first s fundamental solution rows form an identity. Every coordinate
    denominator divides the corresponding primitive Pluecker pivot. As the
    input head stays nonzero mod p and the first s rows stay an identity, the
    normalized rational entries specialize correctly. More intrinsically, a
    primitive characteristic-zero Pluecker vector with integer coefficient
    content one reduces to a nonzero vector in the same Pluecker line: the
    defining complementary shift-row matrix keeps full rank using its endpoint
    triangular minor. A new polynomial gcd can only decrease the height.
    """
    p = PRIME
    rows = [nmod_poly([int(a) % p for a in f], p) for f in coefficients]
    s = len(rows)-1
    n = nmod_poly([0, 1], p)
    zero, one = n*0, n*0+1
    if not rows[-1]:
        raise ArithmeticError("vanishing head at certificate prime")
    window = [[one if j == k else zero for j in range(s)] for k in range(s)]
    denominator, common = one, one
    for t in range(ORDER-s+1):
        op = [f(n+t) for f in rows]
        head = op[-1]
        new = [-sum((op[k]*window[k][j] for k in range(s)), zero) for j in range(s)]
        window = [[entry*head for entry in row] for row in window[1:]] + [new]
        denominator *= head
        content = denominator
        for row in window:
            for entry in row:
                content = content.gcd(entry)
        denominator //= content
        window = [[entry//content for entry in row] for row in window]
        for entry in window[-1]:
            den = denominator // denominator.gcd(entry)
            common = common // common.gcd(den) * den
    return common.degree()


def line_witness():
    # The projective coordinates of the window of (-3)^n u(n) are
    # (-3)^j u(n+j)/u(n); nonzero rational constants do not affect denominators.
    (numer, denom), _, _ = load_modes()
    n, common = fmpq_poly([0, 1]), fmpq_poly([1])
    for j in range(ORDER+1):
        top, bot = numer(n+j)*denom, denom(n+j)*numer
        den = bot // bot.gcd(top)
        common = common // common.gcd(den) * den
        common /= common.leading_coefficient()
    return common.degree()


def main():
    components = load_components()
    upper = 0
    dimensions = 0
    for label in ("31", "211", "22", "4"):
        dim, height = dimension_and_height_bound(components[label])
        dimensions += dim
        upper += height
        print(f"component {label}: dimension={dim}, height <= {height}")
    root = SPEC.parents[1]
    lower = []
    for name in ("global10/common_211_31_order4.json",
                 "combinatorics10/common_22_211_order4.json"):
        data = json.loads((root/name).read_text(encoding="utf-8"))
        lower.append(denominator_witness(data["coefficients"]))
    lower.append(line_witness())
    # verify406_char0 supplies the exhibited intersections of dimensions
    # 4,4,1. Their sum equals the entire dimension defect, so they are exact.
    if dimensions-ORDER != 9 or lower != [421, 414, 415]:
        raise ArithmeticError("unexpected window defects or heights")
    print(f"intersection heights >= {lower}")
    print(f"primitive Q[n] common-operator degree <= {upper-sum(lower)}")


if __name__ == "__main__":
    main()
