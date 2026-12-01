"""Certify an integer (661,62) operator by exact banded polynomial division.

    python verify661_local.py Yint.npy
    python verify661_local.py --self-test
    python verify661_local.py --modular Y256_p2147483647.npz

The candidate is a trusted local NumPy array in Claude's existing format,
indexed by forward shift and ascending power of n. The component operators
are read directly from the published integer JSON. No primes or CRT inputs
are used in the integer certificate. The separate --modular mode certifies
only the supplied finite-field image. The self-test exercises the component
verifier on known products; it does not certify a candidate for A264947.
"""

import argparse
import json
import operator
import time
from functools import reduce
from hashlib import sha256
from math import gcd
from pathlib import Path

import numpy as np
from flint import fmpz, fmpz_poly, nmod_poly


X = fmpz_poly([0, 1])
ONE = fmpz_poly([1])
ZERO = fmpz_poly([])
SPEC = (Path(__file__).resolve().parents[2] / "solutions/P10_A264947"
        / "certificates/research/continuation_10_14/global10/recurrence_spec.json")
EXPECTED = {"4": (5, 24, 18), "31": (253, 16, 0), "22": (12, 54, 48),
            "211": (145, 9, 0), "1111": (1, 0, 0)}


def exact(dividend, divisor):
    quotient, remainder = divmod(dividend, divisor)
    if remainder:
        raise ValueError("nonzero remainder in integer polynomial division")
    return quotient


def integer_content(rows):
    return reduce(gcd, (int(row.content()) for row in rows), 0)


def normalized(poly, modulus):
    if modulus is not None:
        return poly * pow(int(poly.leading_coefficient()), -1, modulus)
    return poly // (poly.content() if poly.leading_coefficient() > 0 else -poly.content())


def load_components():
    data = json.loads(SPEC.read_text(encoding="utf-8"))["components"]
    components = {}
    for record in data:
        label = record["label"]
        polys = [fmpz_poly(list(map(int, c))) for c in record["coefficients"]]
        if label in components or (len(polys)-1, max(p.degree() for p in polys)) != EXPECTED[label][:2]:
            raise ValueError(f"unexpected component {label}")
        components[label] = polys
    if components.keys() != EXPECTED.keys():
        raise ValueError("missing component")
    return components


def endpoint_factor(rows, m, x, modulus):
    """Prove the per-coordinate denominator bound for an order-m multiplier.

    The trailing and leading triangular equations imply that the reduced
    denominator of q_j, up to rational constants, divides both
    prod_{i=0}^j b0(n+i) and prod_{i=j}^m bs(n+i). A prime valuation of the
    gcd of two products is at most its valuation in the product of their
    pairwise gcds. The offset checks below leave only the pairs (j-1,j) and
    (j,j+1), when present. Hence A(n+j) A(n+j+1) clears q_j.

    This bound also works integrally for integer Y and collectively primitive
    L: clear the polynomial denominators by their common primitive product.
    Any rational prime in the remaining LCD of the q_j numerators would give
    a nonzero operator times L=0 in F_p[n][S] after clearing constants.
    The Ore ring is a domain, and each primitive polynomial stays nonzero.
    """
    trailing, leading = normalized(rows[0], modulus), normalized(rows[-1], modulus)
    a = x*0+1
    for t in range(m + 1):
        common = trailing.gcd(leading(x+t))
        if t == 1:
            a = normalized(common, modulus)(x-1)
        elif common.degree() != 0:
            raise ValueError(f"additional endpoint collision at offset {t}")
    return a


def verify_component(candidate, rows, expected_factor_degree=None, modulus=None):
    s, r = len(rows)-1, len(candidate)-1
    m = r-s
    if m < 0 or not candidate[-1]:
        raise ValueError("invalid candidate order for this component")
    if modulus is None and integer_content(rows) != 1:
        raise ValueError("component needs primitive integer content")
    x = X if modulus is None else nmod_poly([0, 1], modulus)
    zero = x*0
    a = endpoint_factor(rows, m, x, modulus)
    if expected_factor_degree is not None and a.degree() != expected_factor_degree:
        raise ValueError("endpoint factor degree mismatch")
    shifted = [a(x+h) for h in range(s+2)]
    for factor in shifted[1:]:
        if a.gcd(factor).degree() != 0:
            raise ValueError("overlapping local denominators")
    head = exact(rows[-1], a)
    kernel = [zero] + [rows[s-h](x+h) for h in range(1, s+1)]
    d = max(row.degree() for row in rows)
    cap = max(c.degree() for c in candidate) - d + 2*a.degree()
    numerators = [zero] * (m+1)
    # z=n+j. P_j(z)=A(z)A(z+1)q_j(z-j). Coefficient s+j of QL=Y,
    # For h descending, accumulate the already known contributions as a
    # single fraction tail/A(z+h+1). Adding the next term gives a denominator
    # A(z+h)A(z+h+1). In a genuine product the factor A(z+h+1) must cancel:
    # all remaining terms, including the diagonal, are regular at its roots.
    # Coprimality above makes this an exact divisibility test, with multiplicity.
    for j in range(m, -s-1, -1):
        tail = zero
        for h in range(min(s, m-j), 0, -1):
            later = numerators[j+h] if j+h >= 0 else zero
            term = kernel[h]*later(x+h) if later else zero
            if a.degree() == 0:
                tail += term
            else:
                tail = exact(shifted[h]*tail + term, shifted[h+1])
        dividend = shifted[1]*candidate[s+j](x-j) - tail
        if j < 0:
            if dividend:
                raise ValueError(f"nonzero bottom residual at shift {s+j}")
        else:
            try:
                q = exact(dividend, head)
            except ValueError as err:
                raise ValueError(f"non-polynomial quotient at multiplier shift {j}") from err
            if q and q.degree() > cap:
                raise ValueError("quotient exceeds predictable degree bound")
            numerators[j] = q
    return a.degree()


def candidate_rows(array, modulus=None):
    if not isinstance(array, np.ndarray) or array.shape != (662, 63):
        raise ValueError("expected a (662,63) NumPy array")
    rows = []
    for row in array:
        if any(isinstance(v, (bool, np.bool_)) for v in row):
            raise ValueError("boolean coefficient")
        coeffs = [operator.index(v) for v in row]
        if modulus is None:
            rows.append(fmpz_poly(coeffs))
        else:
            if any(v < 0 or v >= modulus for v in coeffs):
                raise ValueError("noncanonical residue")
            rows.append(nmod_poly(coeffs, modulus))
    if not rows[-1] or max(row.degree() for row in rows) != 62:
        raise ValueError("expected a nonzero operator of order 661 and degree 62")
    if modulus is None and integer_content(rows) != 1:
        raise ValueError("nonprimitive integer candidate")
    return rows


def self_test(components):
    # Dense integer multipliers for each component yield full shape (661,62).
    for label, rows in components.items():
        start = time.perf_counter()
        s = len(rows)-1
        product = [ZERO]*662
        for i in range(662-s):
            factor = X + i+1
            for h, b in enumerate(rows):
                product[i+h] = product[i+h] + factor*b(X+i)
        degree = max(b.degree() for b in rows)
        scale = (2**1033+1)*(X+1)**(61-degree)+1
        product = [scale * poly for poly in product]
        verify_component(product, rows, EXPECTED[label][2])
        product[0] += 1  # all quotient digits unaffected; final equation must fail
        try:
            verify_component(product, rows, EXPECTED[label][2])
        except ValueError as err:
            if "nonzero bottom residual" not in str(err):
                raise
        else:
            raise AssertionError("corrupted product passed")
        print(f"PASS type {label}: true and corrupted products ({time.perf_counter()-start:.2f}s)", flush=True)
    # A genuinely rational left multiplier: (1+S)L/(n+1)=(1+S)^2.
    verify_component([ONE, 2*ONE, ONE], [X+1, X], 1)
    # Both neighboring factors occur in the middle multiplier coefficient.
    verify_component([ONE, 3*ONE, 3*ONE, ONE], [2*X+3, 2*X+1], 1)
    print("PASS rational-multiplier example")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("candidate", type=Path, nargs="?")
    group.add_argument("--self-test", action="store_true")
    group.add_argument("--modular", type=Path, metavar="ARCHIVE")
    args = parser.parse_args()
    components = load_components()
    if args.self_test:
        self_test(components)
        return
    modulus = None
    path = args.candidate or args.modular
    if args.modular:
        with np.load(path, allow_pickle=False) as data:
            modulus = operator.index(data["p"].item())
            if not 2 <= modulus < 2**63 or not fmpz(modulus).is_prime():
                raise ValueError("unsupported or nonprime modulus")
            rows = candidate_rows(data["Y"], modulus)
        components = {label: [nmod_poly(list(map(int, b.coeffs())), modulus) for b in op]
                      for label, op in components.items()}
    else:
        # Big integer .npy arrays contain pickles. Only use a trusted local input.
        rows = candidate_rows(np.load(path, allow_pickle=True))
    field = "over Z" if modulus is None else f"modulo {modulus}"
    print(f"candidate {field}, SHA256 {sha256(path.read_bytes()).hexdigest()}", flush=True)
    for label, op in components.items():
        start = time.perf_counter()
        degree = verify_component(rows, op, EXPECTED[label][2], modulus)
        print(f"PASS type {label} {field}: endpoint degree {degree} ({time.perf_counter()-start:.2f}s)", flush=True)
    print(f"Certified (661,62) common left multiple of all five operators {field}.")


if __name__ == "__main__":
    main()
