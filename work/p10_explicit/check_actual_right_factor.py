"""Check a polynomial Ore right factor of the compact A264947 operator modulo p.

    python check_actual_right_factor.py compact49.npz actual41.npz

Checks the full polynomial identity D(n) A = U B, with ascending shifts and
ascending powers of n. The primitive polynomial U annihilates B a on a tail
whenever A annihilates a. A modular pass does not lift the identity to Q.
"""

import argparse
from pathlib import Path

import numpy as np
from flint import fmpz, nmod_poly


def read_operator(path):
    with np.load(path, allow_pickle=False) as archive:
        if "P" in archive:
            prime, array = int(archive["p"]), archive["P"]
        else:
            prime, array = int(archive["prime"]), archive["coefficients"]
    if not fmpz(prime).is_prime() or array.ndim != 2 or array.dtype.kind not in "iu":
        raise ValueError(f"invalid modular coefficient table in {path}")
    rows = [nmod_poly([int(c) % prime for c in row], prime) for row in array]
    if not rows or not rows[-1]:
        raise ValueError(f"missing nonzero leading shift in {path}")
    return prime, rows


def checked_quotient(a, b, p):
    width = len(a) - len(b)
    if width < 0:
        raise ValueError("the proposed right factor has greater order")
    n = nmod_poly([0, 1], p)
    zero = nmod_poly([], p)
    quotient = [zero] * (width + 1)
    denominator = nmod_poly([1], p)
    remainder = a.copy()
    for k in reversed(range(width + 1)):
        top = remainder.pop()
        if not top:
            continue
        shifted = [row(n + k) for row in b]
        common = shifted[-1].gcd(top)
        scale, coefficient = shifted[-1] // common, top // common
        denominator *= scale
        quotient = [v * scale for v in quotient]
        quotient[k] += coefficient
        remainder = [v * scale for v in remainder]
        for j, v in enumerate(shifted[:-1]):
            remainder[k+j] -= coefficient * v
    if any(remainder):
        raise ArithmeticError("nonzero right remainder")
    # Check the identity independently, multiplying the two Ore operators.
    product = [zero] * len(a)
    for k, q in enumerate(quotient):
        for j, b_j in enumerate(b):
            product[k+j] += q * b_j(n+k)
    if product != [denominator * v for v in a]:
        raise ArithmeticError("Ore product mismatch")
    content = quotient[-1]
    for v in quotient:
        content = content.gcd(v)
    return [v // content for v in quotient]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dividend", type=Path)
    parser.add_argument("right_factor", type=Path)
    args = parser.parse_args()
    p, dividend = read_operator(args.dividend)
    other, factor = read_operator(args.right_factor)
    if p != other:
        parser.error("use two operators over the same prime")
    q = checked_quotient(dividend, factor, p)
    print(f"PASS full Ore product modulo {p}: orders {len(dividend)-1} = "
          f"{len(q)-1} + {len(factor)-1}, primitive quotient degree {max(v.degree() for v in q)}")
    print("quotient leading-coefficient roots at integers 1..200:",
          [i for i in range(1,201) if not q[-1](i)])


if __name__ == "__main__":
    main()
