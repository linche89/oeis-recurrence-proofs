"""Certify adjacent-shift desingularization for the stored operator over F_p.

Run: python verify_adjacent.py --k 100 182
The optional --exact-index flag tests every offset of the leading and trailing
polynomials up to the requested k. It can certify the full saturation index.
"""

import argparse
from pathlib import Path

import numpy as np
from flint import nmod_poly


def require(condition, message):
    if not condition:
        raise ValueError(message)


def order_one_product_degrees(g, c, degree):
    """Return the two product row degrees for multipliers of order at most one."""
    zero = g * 0
    rows = [[g, zero], [-c, zero + 1]]
    while True:
        # Ties go to the right, as in row weak Popov form.
        pivots = [max(range(2), key=lambda j: (row[j].degree(), j))
                  for row in rows]
        if pivots[0] != pivots[1]:
            break
        j = pivots[0]
        if rows[0][j].degree() < rows[1][j].degree():
            rows.reverse()
        quotient = rows[0][j] // rows[1][j]
        rows[0] = [a - quotient * b for a, b in zip(*rows)]
    # The common numerator denominator is g, and multiplication by L adds
    # degree at infinity because the leading coefficient polynomials in S multiply.
    return sorted(max(a.degree() for a in row) - g.degree() + degree
                  for row in rows)


class TaylorShift:
    """Compute f(n+c) by factorial convolution, for degree f <= d < p."""

    def __init__(self, d, p):
        require(d < p, "Taylor shift requires degree below the characteristic")
        self.d = d
        self.p = p
        self.factorial = [1]
        for i in range(1, d + 1):
            self.factorial.append(self.factorial[-1] * i % p)
        self.inverse_factorial = [1] * (d + 1)
        self.inverse_factorial[d] = pow(self.factorial[d], -1, p)
        for i in range(d, 0, -1):
            self.inverse_factorial[i - 1] = self.inverse_factorial[i] * i % p
        self.unit_kernel = nmod_poly(self.inverse_factorial, p)

    def __call__(self, f, c=1):
        d, p = self.d, self.p
        values = list(map(int, f.coeffs()))
        values.extend([0] * (d + 1 - len(values)))
        data = nmod_poly([values[i] * self.factorial[i] % p
                          for i in range(d, -1, -1)], p)
        kernel = self.unit_kernel
        if c != 1:
            powers = [1]
            for _ in range(d):
                powers.append(powers[-1] * c % p)
            kernel = nmod_poly([a * b % p for a, b in
                                zip(self.inverse_factorial, powers)], p)
        product = data * kernel
        return nmod_poly([int(product[d-i]) * self.inverse_factorial[i] % p
                          for i in range(d + 1)], p)


def load_operator(path):
    with np.load(path) as archive:
        p = int(archive["p"])
        coeff = [nmod_poly(row.tolist(), p) for row in archive["P"]]
    return p, coeff


def adjacent_data(coeff, shift):
    """Verify the full adjacent Ore divisibility and return (G,c)."""
    order = len(coeff) - 1
    trailing, leading = coeff[0], coeff[-1]
    g = trailing.gcd(shift(leading))
    require(g.degree() > 0, "adjacent shifts have trivial candidate divisor")
    pivot = leading
    shifted_pivot = shift(coeff[-2])
    gcd, inverse, _ = pivot.xgcd(g)
    require(gcd.is_one(), "leading coefficient is not a unit modulo G")
    c = (shifted_pivot * inverse) % g
    # Compare every coefficient of SL - c L, including both endpoints.
    zero = leading * 0
    for j in range(order + 2):
        a = coeff[j] if j <= order else zero
        b = shift(coeff[j - 1]) if j > 0 else zero
        require(((b - c * a) % g).is_zero(), f"residue at shift {j} is nonzero")
    content = leading
    for a in coeff:
        content = content.gcd(a)
        if content.is_one():
            break
    require(content.is_one(), "the order-one lattice requires primitive input")
    return g, c


def additional_offsets(coeff, shift, k):
    collisions = []
    for i in range(-k, k + 1):
        if i != 1:
            common_degree = coeff[0].gcd(shift(coeff[-1], i)).degree()
            if common_degree:
                collisions.append((i, common_degree))
    return collisions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path(__file__).with_name("op406_p1.npz"))
    parser.add_argument("--k", type=int, nargs="+", default=[100])
    parser.add_argument("--exact-index", action="store_true")
    args = parser.parse_args()
    require(min(args.k) >= 0, "k must be nonnegative")
    p, coeff = load_operator(args.input)
    order = len(coeff) - 1
    degree = max(a.degree() for a in coeff)
    shift = TaylorShift(degree, p)
    g, c = adjacent_data(coeff, shift)
    print(f"p={p}, order={order}, degree={degree}, deg G={g.degree()}")
    print(f"all {order + 2} coefficients of SL - c L vanish modulo G")
    print("k=1 exact product Popov row degrees:", order_one_product_degrees(g, c, degree))
    collisions = []
    if args.exact_index:
        collisions = additional_offsets(coeff, shift, max(args.k))
        print("additional offsets and degrees:", collisions)
    for k in args.k:
        total = (k + 1) * degree - k * g.degree()
        # The split minor made from the first t and the last k+1-t columns
        # contains trailing shifts i<t and leading shifts j>=t. A prime
        # divisor can be forced in every split only by a trailing mark i
        # followed by a leading mark j>=i. If j=i+1 is the only permitted
        # such offset, cuts at t=i and t=i+2 bound its gcd valuation by
        # that in G(n+i). Negative collisions do not enter this argument.
        exact = args.exact_index and not any(0 <= i <= k for i, _ in collisions)
        sign = "=" if exact else "<="
        print(f"k={k}, sum of product Popov degrees {sign} {total}, "
              f"minimum degree <= {total // (k + 1)}")


if __name__ == "__main__":
    main()
