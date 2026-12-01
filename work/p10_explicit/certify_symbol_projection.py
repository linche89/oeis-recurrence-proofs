"""Bound the height of an integer common multiple lifting a saved canonical line.

Assume order 661, degree 62, degree at shift 661 at most 34, and that its
primitive integer row reduces to each supplied projective line. The top
symbol T has degree at most 660 in the shift and is a multiple F Q over Z.
Normalize the modular Q by its constant to project small-index coefficients at
both ends. The nonzero constant in each modular projection forces a nonzero
integer projection. The printed inequality uses only exact integer arithmetic.
"""

import argparse
from math import comb, isqrt
from pathlib import Path

import numpy as np
from flint import fmpz, fmpz_poly, nmod_poly

from certify_height_projection import canonical_rows, gram_lower_squared, projected_lattice
from height_symbol import COMPS, mahler_witness, primitive_symbol
from symbol_coordinates import symbol_data


def quotient31_symbol_bound(symbol, records):
    terms = dict(COMPS)["31"]
    n_degree = max(len(row) for row in terms) - 1
    top = fmpz_poly([row[n_degree] if len(row) > n_degree else 0 for row in terms])
    primitive = primitive_symbol(terms)
    cofactor, rem = divmod(fmpz_poly(symbol), primitive)
    if rem or cofactor.content() != 1 or any(top.content() % p == 0 for p, _ in records):
        raise ArithmeticError("Unexpected type-31 common symbol or prime")
    # F=P31 G, top(L31)=±c P31. Since G is primitive, c divides every
    # coefficient of Q in G Q=±c top(X). Thus top(X)=±G (Q/c), with
    # integer Q/c on the same projective lines as Q at all selected primes.
    return mahler_witness(cofactor, 7)[1], 661 - (len(terms)-1) + 1


def quotient_lines(records, symbol, degree):
    result = []
    for p, row in records:
        divisor = nmod_poly(symbol, p)
        top = nmod_poly(list(map(int, row[:, 62])), p)
        quo, rem = divmod(top, divisor)
        if divisor.degree() != len(symbol)-1 or rem or quo.degree() != degree or not quo[0]:
            raise ArithmeticError(f"Unexpected top symbol or quotient at p={p}")
        normalized = quo * pow(int(quo[0]), -1, p)
        result.append((p, np.array(normalized.coeffs(), dtype=np.int64)))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--prime-count", type=int, help="use the smallest N primes by value")
    parser.add_argument("--dimension", type=int, nargs="+", default=[41])
    snapshots = parser.add_mutually_exclusive_group()
    snapshots.add_argument("--snapshot-68", action="store_true",
                           help="use the 68 primes in the Nov 29 initial snapshot")
    snapshots.add_argument("--snapshot-88", action="store_true",
                           help="use the 88 primes in the Nov 29 20:10 snapshot")
    parser.add_argument("--factor31", action="store_true",
                        help="also certify the height of the integral quotient X in Y=X L31")
    parser.add_argument("--unweighted", action="store_true")
    args = parser.parse_args()
    records = canonical_rows(args.directory)
    if args.snapshot_68 or args.snapshot_88:
        count, lo_large = (68, 2147482409) if args.snapshot_68 else (88, 2147481937)
        intervals = [(134217467, 134217689), (lo_large, 2147483647)]
        expected = {p for lo, hi in intervals for p in range(lo, hi+1, 2) if fmpz(p).is_prime()}
        records = [(p, row) for p, row in records if p in expected]
        if len(records) != count:
            raise ValueError("one or more snapshot primes are missing")
    if args.prime_count is not None:
        if not 1 <= args.prime_count <= len(records):
            parser.error("--prime-count is outside the available range")
        records = records[:args.prime_count]
    symbol, b = symbol_data()
    degree = 660 - (len(symbol)-1)
    quotients = quotient_lines(records, symbol, degree)
    if args.factor31:
        quotient_b, quotient_width = quotient31_symbol_bound(symbol, records)
    print(f"{len(records)} primes, F degree {len(symbol)-1}, "
          f"Mahler(F) > 2^{b}, quotient degree {degree}", flush=True)
    for dim in args.dimension:
        if not 2 <= dim <= degree + 1:
            parser.error("bad projection dimension")
        indices = sorted(range(degree+1), key=lambda j: (min(j, degree-j), j))[:dim]
        modulus, lattice = projected_lattice(quotients, indices[1:])
        # Equalize the coefficient bounds while preserving integrality. Scale
        # complete columns of the basis, including the congruence generators.
        limits = [comb(degree, j) for j in indices]
        weights = [1 if args.unweighted else max(limits)//limit for limit in limits]
        for j, weight in enumerate(weights):
            if weight > 1:
                for i in range(dim):
                    lattice[i, j] *= weight
        num, den = gram_lower_squared(lattice)
        # ||weighted proj Q||^2 <= sum_j (w_j binom(degree,j))^2 Mahler(Q)^2,
        # Mahler(F) Mahler(Q) = Mahler(T) <= sqrt(661) max|Y|.
        # Strictness comes from the Graeffe witness for F.
        sum_squares = sum((w * limit)**2 for w, limit in zip(weights, limits))
        lower = 1 + isqrt((int(num) << (2*b)) // (int(den) * 661 * sum_squares))
        print(f"dimension={dim}, indices={indices}, modulus_bits={modulus.bit_length()}, "
              f"required_coefficient_bits={lower.bit_length()}", flush=True)
        if args.factor31:
            bound_x = 1 + isqrt((int(num) << (2*quotient_b)) //
                                (int(den) * quotient_width * sum_squares))
            print(f"Mahler(F/P31) > 2^{quotient_b}, "
                  f"required_quotient31_coefficient_bits={bound_x.bit_length()}", flush=True)


if __name__ == "__main__":
    main()
