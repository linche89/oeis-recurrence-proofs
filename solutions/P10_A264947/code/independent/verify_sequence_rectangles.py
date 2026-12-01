"""Certify actual-sequence exclusions (50,50) and (405,4).

The characteristic-zero input is the separately verified upper bound 406
on the dimension of the generic observation space for the five operators.
Every component head is regular modulo 65521 throughout the window below.
The first 406 rows have a unit minor. Its columns therefore span the whole
window over Q, and the actual scalar initial terms determine coordinates
integral at 65521, even if individual spectral initial states are complex.
The n=4 determinants also exclude eventual recurrences by the paper's
regular-tail observability lemma for the five-component system.
"""

import json
from pathlib import Path

import numpy as np
from flint import fmpz, nmod_mat


BASE = Path(__file__).resolve().parents[2] / "certificates" / "research" / "continuation_10_14"
P, START, RANK, LAST = 65521, 1000, 406, 2654


def observation(rows):
    order = len(rows) - 1
    length = LAST - START + 1
    coeffs = np.zeros((order + 1, max(map(len, rows))), dtype=np.int64)
    for j, row in enumerate(rows):
        coeffs[j, :len(row)] = [int(a) % P for a in row]
    n = np.arange(START, LAST - order + 1, dtype=np.int64)
    evaluated = np.zeros((len(n), order + 1), dtype=np.int64)
    for column in reversed(coeffs.T):
        evaluated = (evaluated * n[:, None] + column) % P
    states = np.zeros((length, order), dtype=np.int64)
    states[:order] = np.eye(order, dtype=np.int64)
    for i, line in enumerate(evaluated):
        if not line[-1]:
            raise ArithmeticError(f"singular component at n={START+i}")
        # Each dot product is bounded by 253*(65521-1)^2 before reduction.
        acc = (line[:-1] @ states[i:i+order]) % P
        states[i+order] = -pow(int(line[-1]), -1, P) * acc % P
    return states


def certified_terms():
    spec = json.loads((BASE / "global10" / "recurrence_spec.json").read_text(encoding="utf-8"))
    inputs = {item["label"]: item["coefficients"] for item in spec["components"]}
    if {key: len(op)-1 for key, op in inputs.items()} != {"4":5, "31":253, "22":12, "211":145, "1111":1}:
        raise ValueError("unexpected components or orders")
    file = BASE / "combinatorics10" / "terms_mod_65521_extended.txt"
    pairs = [tuple(map(int, line.split())) for line in file.read_text().splitlines() if line.strip()]
    if [i for i, _ in pairs] != list(range(1481)):
        raise ValueError("unexpected input table")
    known = np.array([v % P for _, v in pairs], dtype=np.int64)
    window = np.concatenate([observation(rows) for rows in inputs.values()], axis=1)
    reduced, rank = nmod_mat(window[:RANK].tolist(), P).rref()
    if rank != RANK:
        raise ArithmeticError("missing unit minor of size 406")
    pivots = [next(j for j in range(window.shape[1]) if reduced[i,j]) for i in range(rank)]
    basis = window[:, pivots]
    coordinates = nmod_mat(basis[:RANK].tolist(), P).solve(
        nmod_mat([[int(x)] for x in known[START:START+RANK]], P))
    suffix = nmod_mat(basis.tolist(), P) * coordinates
    extension = np.array([int(v) for v in suffix.entries()], dtype=np.int64)
    if not np.array_equal(extension[:len(known)-START], known[START:]):
        raise ArithmeticError("window extension disagrees with counting table")
    return np.concatenate((known[:START], extension))


def determinant(terms, order, degree, first):
    size = (order+1)*(degree+1)
    n = np.arange(first, first+size, dtype=np.int64)
    matrix = np.empty((size, size), dtype=np.int64)
    power = np.ones(size, dtype=np.int64)
    for k in range(degree+1):
        for j in range(order+1):
            matrix[:, j*(degree+1)+k] = power * terms[n+j] % P
        power = power * n % P
    return int(nmod_mat(matrix.tolist(), P).det())


def main():
    if not fmpz(P).is_prime():
        raise ArithmeticError("the witness modulus must be prime")
    terms = certified_terms()
    for order, degree, first, expected in ((50,50,1,1567), (405,4,1,62972),
                                           (50,50,4,34497), (405,4,4,5118)):
        value = determinant(terms, order, degree, first)
        if value != expected:
            raise ArithmeticError(f"unexpected determinant for {(order, degree)}: {value}")
        print(f"PASS: order={order} degree={degree} first={first} determinant={value} modulo {P}")


if __name__ == "__main__":
    main()
