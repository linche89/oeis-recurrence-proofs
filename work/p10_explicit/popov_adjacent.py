"""Compute an exact reduced rational multiplier basis in the collision-free range.

    python popov_adjacent.py 1 --backend flint
    sage -python popov_adjacent.py 100 --backend sage --save-shortest q100.npz

Both backends need numpy and python-flint. The Sage backend uses shifted
polynomial-matrix Popov form. The FLINT backend performs elementary polynomial
row operations and is intended for small k. Output archives encode q_j as
num_<row>_<j> / den_<j> with ascending polynomial coefficients. A missing
numerator is zero. The multiplier on the left of L is sum_j q_j S^j.
"""

import argparse
from pathlib import Path

import numpy as np

from verify_adjacent import TaylorShift, additional_offsets, adjacent_data, load_operator, require


def cleared_basis(k, g, c, shift):
    """Column-clear the two diagonals of the verified rational basis."""
    one = g * 0 + 1
    edges = [one] + [shift(g, i) for i in range(k)] + [one]
    den = [edges[j] * edges[j + 1] for j in range(k + 1)]
    entries = {(0, 0): den[0]}
    for i in range(1, k + 1):
        entries[i, i - 1] = -shift(c, i - 1) * edges[i - 1]
        entries[i, i] = edges[i + 1]
    return entries, den


def flint_popov(m, entries, shifts, zero):
    rows = [[entries.get((i, j), zero) for j in range(m)] for i in range(m)]

    def pivot(row):
        return max((j for j, a in enumerate(row) if not a.is_zero()),
                   key=lambda j: (row[j].degree() + shifts[j], j))

    def subtract(i, h, j):
        quotient = rows[i][j] // rows[h][j]
        rows[i] = [a - quotient * b for a, b in zip(rows[i], rows[h])]

    while True:
        seen = {}
        for i, row in enumerate(rows):
            j = pivot(row)
            if j in seen:
                h = seen[j]
                if row[j].degree() < rows[h][j].degree():
                    i, h = h, i
                subtract(i, h, j)
                break
            seen[j] = i
        else:
            break

    rows.sort(key=pivot)
    for i, row in enumerate(rows):
        scale = pow(int(row[i].leading_coefficient()), -1, int(row[i].modulus()))
        rows[i] = [scale * a for a in row]
    for i in range(m):
        while True:
            offending = [j for j in range(m) if i != j
                         and rows[i][j].degree() >= rows[j][j].degree()]
            if not offending:
                break
            j = max(offending, key=lambda t: (rows[i][t].degree() + shifts[t], t))
            subtract(i, j, j)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("--input", type=Path, default=Path(__file__).with_name("op406_p1.npz"))
    parser.add_argument("--backend", choices=["sage", "flint"], default="sage")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--save-shortest", type=Path)
    group.add_argument("--save-basis", type=Path)
    args = parser.parse_args()
    k = args.k
    require(k >= 0, "k must be nonnegative")
    p, coeff = load_operator(args.input)
    degree = max(a.degree() for a in coeff)
    shift = TaylorShift(degree, p)
    g, c = adjacent_data(coeff, shift)
    collisions = additional_offsets(coeff, shift, k)
    require(not collisions, f"additional local saturation is needed at {collisions}")
    entries, den = cleared_basis(k, g, c, shift)
    shifts = [degree - d.degree() for d in den]
    m = k + 1
    if args.backend == "sage":
        from sage.all import GF, PolynomialRing, matrix
        ring = PolynomialRing(GF(p), "n")
        a = matrix(ring, m, m, {ij: ring(list(map(int, f.coeffs())))
                               for ij, f in entries.items()}, sparse=False)
        basis = a.popov_form(shifts=shifts)
        require(basis.is_popov(shifts=shifts), "Sage output is not in shifted Popov form")
        degrees = list(map(int, basis.row_degrees(shifts=shifts)))

        def coefficients(i, j):
            return list(map(int, basis[i, j].list()))
    else:
        rows = flint_popov(m, entries, shifts, g * 0)
        degrees = [max(a.degree() + shifts[j] for j, a in enumerate(row) if not a.is_zero())
                   for row in rows]

        def coefficients(i, j):
            return list(map(int, rows[i][j].coeffs()))

    total = m * degree - k * g.degree()
    require(sum(degrees) == total, "row degrees disagree with the determinantal index")
    print(f"product row degrees in pivot order: {degrees}")
    print(f"sum={total}, minimum={min(degrees)}")
    output = args.save_shortest or args.save_basis
    if output:
        indices = [degrees.index(min(degrees))] if args.save_shortest else list(range(m))
        data = {"p": p, "k": k, "rows": indices, "degrees": degrees}
        for j, d in enumerate(den):
            data[f"den_{j}"] = np.array(d.coeffs(), dtype=np.uint32)
        for i in indices:
            for j in range(m):
                values = coefficients(i, j)
                if values:
                    data[f"num_{i}_{j}"] = np.array(values, dtype=np.uint32)
        np.savez_compressed(output, **data)


if __name__ == "__main__":
    main()
