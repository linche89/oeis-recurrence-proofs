"""Extract a primitive, smallest-order rational combination of PML output rows.

The output is a recurrence modulo one prime. Recheck every coefficient
identity against the given genuine term array, including after gcd removal.
Dependencies: numpy, python-flint.
"""

import argparse
from pathlib import Path

import numpy as np
from flint import nmod_poly


def read_rows(path):
    rows = []
    prime = None
    for line in path.read_text().splitlines():
        fields = line.split()
        if fields[0] == "p":
            p = int(fields[1])
            if prime is not None and prime != p:
                raise ValueError("mixed primes")
            prime = p
            rows.append([])
        else:
            if int(fields[0]) != len(rows[-1]):
                raise ValueError("misnumbered coefficient row")
            rows[-1].append(nmod_poly(list(map(int, fields[1:])), prime))
    if not rows or not all(rows):
        raise ValueError("no nonempty candidates")
    width = max(map(len, rows))
    for row in rows:
        row.extend([nmod_poly([], prime)] * (width - len(row)))
    return prime, rows


def primitive(row):
    nonzero = [entry for entry in row if entry]
    if not nonzero:
        return []
    divisor = nonzero[0]
    for entry in nonzero[1:]:
        divisor = divisor.gcd(entry)
        if divisor.degree() == 0:
            return row
    return [entry // divisor for entry in row] if divisor.degree() > 0 else row


def minimal_combination(rows, p):
    for col in reversed(range(len(rows[0]))):
        candidates = [(row[col].degree(), i) for i, row in enumerate(rows) if row[col]]
        if not candidates:
            for row in rows:
                row.pop()
            continue
        if len(rows) == 1:
            break
        _, i = min(candidates)
        pivot = rows.pop(i)
        next_rows = []
        for row in rows:
            if row[col]:
                divisor = row[col].gcd(pivot[col])
                a, b = pivot[col] // divisor, row[col] // divisor
                reduced = primitive([a*u-b*v for u, v in zip(row[:col], pivot[:col])])
                if reduced:
                    next_rows.append(reduced)
            else:
                next_rows.append(row[:col])
        if not next_rows:
            rows = [pivot]
            break
        rows = next_rows
    row = primitive(rows[0])
    normalizer = pow(int(row[-1].leading_coefficient()), -1, p)
    return [poly*normalizer for poly in row]


def evaluate_row(row, terms, p, first):
    # Consecutive-point Lagrange interpolation reduces each long evaluation
    # to a single polynomial product. Its denominators are units since N<p.
    degree = max(poly.degree() for poly in row)
    count = len(terms)-len(row)+1
    if not 0 <= first < count < p or degree >= count:
        raise ValueError("need degree < number of sample points < prime")
    if p >= 2**31:
        raise ValueError("the residue products use signed 64-bit storage")
    fac = [1] * count
    for i in range(1, count):
        fac[i] = fac[i-1]*i % p
    invfac = [1] * count
    invfac[-1] = pow(fac[-1], -1, p)
    for i in range(count-1, 0, -1):
        invfac[i-1] = invfac[i]*i % p
    inv = nmod_poly([0]+[invfac[i]*fac[i-1] % p for i in range(1, count)], p)
    coeff = [(-1 if (degree-i)%2 else 1)*invfac[i]*invfac[degree-i] % p for i in range(degree+1)]
    mult = np.asarray([fac[i]*invfac[i-degree-1] % p for i in range(degree+1, count)], dtype=np.int64)
    res = np.zeros(count, dtype=np.int64)
    for j, poly in enumerate(row):
        base = [int(poly(i)) for i in range(degree+1)]
        weights = nmod_poly([v*k % p for v,k in zip(base,coeff)],p)
        table = weights.mul_low(inv,count)
        hi = np.asarray([int(table[i]) for i in range(degree+1, count)], dtype=np.int64)*mult % p
        vals = np.concatenate((np.asarray(base,dtype=np.int64), hi))
        res = (res + vals*terms[j:j+count]) % p
    return res, np.flatnonzero(res[first:])+first


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path, help="text output of guess_sequence_pml")
    parser.add_argument("terms", type=Path, help="genuine scalar term array, indexed from zero")
    parser.add_argument("output", type=Path, help="normalized coefficient array .npz")
    parser.add_argument("--first", type=int, default=4)
    parser.add_argument("--unique-min-degree", action="store_true",
                        help="choose the unique lowest-degree surviving row at the original order")
    args = parser.parse_args()
    p, rows = read_rows(args.rows)
    if args.unique_min_degree:
        degrees = [max(poly.degree() for poly in row) for row in rows]
        best = min(degrees)
        if degrees.count(best) != 1:
            raise ValueError(f"the lowest degree {best} has {degrees.count(best)} basis rows")
        rows = [rows[degrees.index(best)]]
    row = minimal_combination(rows,p)
    degree = max(poly.degree() for poly in row)
    terms = np.load(args.terms, allow_pickle=False)
    if terms.ndim != 1 or terms.dtype.kind not in "iu" or np.any(terms < 0) or np.any(terms >= p):
        raise ValueError("invalid genuine term array")
    res, bad = evaluate_row(row, terms.astype(np.int64), p, args.first)
    if len(bad):
        raise ArithmeticError(f"recurrence failed at indices {bad[:10]}")
    coeffs = np.zeros((len(row),degree+1), dtype=np.uint32)
    for i, poly in enumerate(row):
        coeffs[i,:len(poly)] = [int(x) for x in poly]
    np.savez_compressed(args.output,prime=p,coefficients=coeffs,first=args.first,last=len(res)-1)
    print(f"prime={p} order={len(row)-1} degree={degree} valid_n={args.first}..{len(res)-1} earliest_residues={res[:args.first].tolist()}",flush=True)


if __name__ == "__main__":
    main()
