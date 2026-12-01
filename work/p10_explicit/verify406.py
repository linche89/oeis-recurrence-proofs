"""Certify the supplied order-406 LCLM in F_p(n)[S], p = 134217689.

Run with Python, numpy and python-flint: python work/p10_explicit/verify406.py

For a component of order s and coefficient degree d, pseudo-reduction of
the candidate (order r, degree D) gives remainders of degree <= D+(r-s+1)d.
At each of one more than this many distinct residues, test the candidate
on a full basis of component solutions.  Both end coefficients are units
throughout the sampled interval, so the basis remains full after shifting.
The pseudo-remainder thus evaluates to zero in all coordinates at every
point, and is identically zero.  Full rank in the first r rows of a single
combined window excludes smaller-order common left multiples.  A polynomial
gcd checks that the stored array is primitive.  No cached kernel samples or
integer coefficient reconstruction enter this verification.
"""

from pathlib import Path

import flint
import numpy as np

import core


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_component(label, matrix, values, order, bound, start, p):
    size = matrix.shape[0] - 1
    count = bound + 1
    points = np.arange(start, start + count + order, dtype=np.int64)
    coefficients = core.horner(matrix, points, p).T.copy()
    solutions = np.zeros((count + order, size), dtype=np.int64)
    solutions[:size] = np.eye(size, dtype=np.int64)
    for i in range(count + order - size):
        row = coefficients[i]
        require(row[0] and row[-1], f"Singular {label} transition at {start+i}")
        next_values = (row[:-1] @ solutions[i:i+size]) % p
        solutions[i+size] = (-pow(int(row[-1]), -1, p) * next_values) % p
    for i in range(count):
        residuals = (values[i] @ solutions[i:i+order+1]) % p
        require(np.all(residuals == 0), f"Nonzero {label} residual at {start+i}")
    print(f"PASS type {label}: {count} points, {size} solutions", flush=True)


def main():
    with np.load(Path(__file__).with_name("op406_p1.npz")) as archive:
        p = int(archive["p"])
        rows = archive["P"]
    require(p == 134217689 and flint.fmpz(p).is_prime(), "Unexpected modulus")
    ctx = flint.fmpz_mod_poly_ctx(p)
    polys = [ctx(row.tolist()) for row in rows]
    order = len(polys) - 1
    degree = max(poly.degree() for poly in polys)
    require((order, degree, polys[-1].degree()) == (406, 7684, 7684), "Unexpected dimensions")
    content = polys[-1]
    for poly in polys:
        content = content.gcd(poly)
        if content.is_one():
            break
    require(content.is_one(), "Nonprimitive operator")

    # Each matrix-vector product sums at most this many reduced products.
    terms = max(order + 1, max(core.ORDERS))
    require(terms * (p - 1)**2 <= np.iinfo(np.int64).max, "Possible int64 overflow")
    start = 1000
    window = core.window_matrix(start, p, L=order)
    require(window is not None, "Singular rank witness")
    rank = core.to_nmod(window, p).rank()
    require(rank == order, "Rank witness failed")
    print(f"PASS primitive order {order}, degree {degree}, rank {rank} at n={start}", flush=True)

    matrices = core.coeffs_mod(p)
    bounds = [degree + (order - size + 1) * (matrix.shape[1] - 1)
              for size, matrix in zip(core.ORDERS, matrices)]
    require(start + max(bounds) + order < p, "Sampling interval wraps around the field")
    points = list(range(start, start + max(bounds) + 1))
    values = np.empty((len(points), order + 1), dtype=np.int64)
    for j, poly in enumerate(polys):
        values[:, j] = [int(value) for value in poly.multipoint_evaluate(points)]
    for (label, _), matrix, bound in zip(core.COMPS, matrices, bounds):
        verify_component(label, matrix, values, order, bound, start, p)
    print(f"Certified primitive LCLM over F_{p}(n).")


if __name__ == "__main__":
    main()
