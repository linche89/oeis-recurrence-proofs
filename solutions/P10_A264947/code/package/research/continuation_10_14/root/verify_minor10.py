#!/usr/bin/env python3
"""Independent integer-only NumPy check of a specified exclusion minor.

NumPy is used solely for signed 64-bit integer arithmetic. Every product is
less than p^2 < 2^63; reductions occur before subtraction. No floating-point
operation, approximate rank, or guessed recurrence is used.
"""
from pathlib import Path
import argparse
import hashlib
import json
import math
import time
import numpy as np


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--terms', type=Path, default=Path(__file__).resolve().parents[1]/'combinatorics10/terms_mod_1000000007.txt')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--prime', type=int, default=1000000007)
    parser.add_argument('--order', type=int, default=30)
    parser.add_argument('--degree', type=int, default=30)
    parser.add_argument('--expected', type=int, default=414167727)
    args = parser.parse_args()
    start = time.perf_counter()
    p, order, degree, first = args.prime, args.order, args.degree, 1
    assert p > 2 and p % 2 and order >= 0 and degree >= 0
    assert all(p%d for d in range(3, math.isqrt(p)+1, 2))
    assert p*p < 2**63
    lines = [tuple(map(int, line.split())) for line in args.terms.read_text().splitlines() if line.strip()]
    assert [n for n, a in lines] == list(range(len(lines)))
    a = np.array([a%p for n, a in lines], dtype=np.int64)
    size = (order+1)*(degree+1)
    n = np.arange(first, first+size, dtype=np.int64)
    power = np.ones(size, dtype=np.int64)
    M = np.empty((size, size), dtype=np.int64)
    for k in range(degree+1):
        for j in range(order+1):
            M[:, j*(degree+1)+k] = power*a[n+j]%p
        power = power*n%p
    determinant = 1
    for j in range(size):
        candidates = np.flatnonzero(M[j:, j])
        if len(candidates) == 0:
            determinant = 0
            break
        pivotrow = j+int(candidates[0])
        if pivotrow != j:
            M[[j, pivotrow], j:] = M[[pivotrow, j], j:]
            determinant = -determinant%p
        pivot = int(M[j, j])
        determinant = determinant*pivot%p
        multipliers = M[j+1:, j]*pow(pivot, -1, p)%p
        product = multipliers[:, None]*M[j, j+1:][None, :]%p
        M[j+1:, j+1:] = (M[j+1:, j+1:]-product)%p
        M[j+1:, j] = 0
    assert determinant == args.expected and determinant != 0, determinant
    result = {'result': 'PASS', 'prime': p, 'rows': size, 'order': order,
              'degree': degree, 'first_index': first, 'last_index': first+size-1,
              'determinant': determinant,
              'terms_sha256': hashlib.sha256(args.terms.read_bytes()).hexdigest(),
              'arithmetic': 'independent numpy int64 elimination, products < p^2 < 2^63',
              'seconds': round(time.perf_counter()-start, 3)}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
