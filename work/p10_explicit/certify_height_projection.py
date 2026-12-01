"""Lower-bound the height of every nonzero common integer lift of saved canonical rows.

The certificate is relative to the supplied modular rows. Applying it to a
characteristic-zero RREF row requires that its reduction agrees at these primes.
Every computation used to certify the bound is exact, including the check on
the change of lattice basis. LLL only helps find a stronger basis for the bound.
"""

import argparse
from math import isqrt
from pathlib import Path
from random import Random

import numpy as np
from flint import fmpz, fmpz_mat


def canonical_rows(directory):
    records = []
    for path in directory.glob("Y256_p*.npz"):
        with np.load(path) as archive:
            prime = int(archive["p"])
            row = archive["Y"]
            if (not fmpz(prime).is_prime() or row.shape != (662, 63)
                    or int(archive["D"]) != 62 or row[-1, 34] != 1
                    or row[-1, 35:].any()):
                raise ValueError(f"Unexpected prime, shape, degree or pivot in {path}")
            records.append((prime, row))
    records.sort(key=lambda pair: pair[0])
    if not records or len({p for p, _ in records}) != len(records):
        raise ValueError("Need distinct primes and at least one saved row")
    return records


def projected_lattice(records, coordinates):
    residues = [0] * len(coordinates)
    modulus = 1
    for prime, row in records:
        inverse = pow(modulus, -1, prime)
        for i, index in enumerate(coordinates):
            correction = (int(row.flat[index]) - residues[i]) * inverse % prime
            residues[i] += modulus * correction
        modulus *= prime
    n = 1 + len(coordinates)
    basis = fmpz_mat(n, n)
    basis[0, 0] = 1
    for j, residue in enumerate(residues, 1):
        basis[0, j] = residue
        basis[j, j] = modulus
    return modulus, basis


def gram_lower_squared(basis):
    """Return an exact numerator and denominator bounding squared norms from below."""
    reduced, transform = basis.lll(transform=True)
    if abs(transform.det()) != 1 or transform * basis != reduced:
        raise ArithmeticError("Change of basis failed exact verification")
    gram = reduced * reduced.transpose()
    n = reduced.nrows()
    # The i-th squared Gram-Schmidt length equals G_i / G_{i-1},
    # where G_i is the i-th leading principal determinant of the Gram matrix.
    # Any lattice vector has squared norm at least the smallest such ratio,
    # by projecting at its last nonzero integral basis coefficient.
    previous = fmpz(1)
    numerator = denominator = None
    for i in range(1, n + 1):
        minor = fmpz_mat([[gram[a, b] for b in range(i)] for a in range(i)])
        determinant = minor.det()
        if determinant <= 0:
            raise ArithmeticError("Gram matrix lost positive definiteness")
        if numerator is None or determinant * denominator < numerator * previous:
            numerator, denominator = determinant, previous
        previous = determinant
    return int(numerator), int(denominator)


def height_lower_bound(basis):
    numerator, denominator = gram_lower_squared(basis)
    # Every nonzero integral lattice vector satisfies n*H^2 >= num/den.
    return 1 + isqrt((numerator - 1) // (denominator * basis.ncols()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--coordinates", type=int, default=40)
    parser.add_argument("--prime-count", type=int, help="use the smallest N primes by value")
    parser.add_argument("--seed", type=int, default=264947)
    args = parser.parse_args()
    records = canonical_rows(args.directory)
    if args.prime_count is not None:
        if not 1 <= args.prime_count <= len(records):
            parser.error("--prime-count is outside the available range")
        records = records[:args.prime_count]
    # Positions following the pivot in ascending array order are identically zero.
    pivot = 661 * 63 + 34
    if not 1 <= args.coordinates <= pivot:
        parser.error("--coordinates is outside the available range")
    coordinates = Random(args.seed).sample(range(pivot), args.coordinates)
    modulus, basis = projected_lattice(records, coordinates)
    print(f"primes={len(records)} modulus_bits={modulus.bit_length()} "
          f"nonpivot_coordinates={args.coordinates} seed={args.seed}", flush=True)
    print("coordinates (shift, power):", [divmod(j, 63) for j in coordinates], flush=True)
    # A nonzero lift with zero pivot is zero modulo M in every coordinate,
    # so its height is at least M even if all sampled coordinates vanish.
    bound = min(modulus, height_lower_bound(basis))
    print(f"Any nonzero full integer lift of the modular lines has height >= {bound}")
    print(f"At least {bound.bit_length()} coefficient bits are necessary.")


if __name__ == "__main__":
    main()
