"""Certify the (order <= 37, degree <= 37) exclusion for A264947 on n >= 1.

The first 1443 equations use the published counting table. The last equation
is the necessary condition T(81)=0 for the leading degree symbol of any
annihilator. If its degree is below 37 then this last equation holds trivially.
Run with Python, NumPy and python-flint.
"""

from pathlib import Path

import numpy as np
from flint import fmpz, nmod_mat


TABLE = (Path(__file__).resolve().parents[2] / "certificates" / "research" /
         "continuation_10_14" / "combinatorics10" / "terms_mod_65521_extended.txt")
P = 65521
ORDER = DEGREE = 37
EXPECTED = 50625


def main():
    if not fmpz(P).is_prime():
        raise ArithmeticError("the witness modulus must be prime")
    table = [tuple(map(int, line.split())) for line in TABLE.read_text().splitlines() if line.strip()]
    size = (ORDER + 1) * (DEGREE + 1)
    if [i for i, _ in table] != list(range(size + ORDER)):
        raise ValueError("expected terms indexed consecutively from 0 to 1480")
    a = np.array([v % P for _, v in table], dtype=np.int64)
    indices = np.arange(1, size, dtype=np.int64)
    power = np.ones(size - 1, dtype=np.int64)
    data = np.empty((size, size), dtype=np.int64)
    for k in range(DEGREE + 1):
        for j in range(ORDER + 1):
            column = j * (DEGREE + 1) + k
            data[:-1, column] = power * a[indices + j] % P
            data[-1, column] = pow(81, j, P) if k == DEGREE else 0
        power = power * indices % P
    determinant = int(nmod_mat(data.tolist(), P).det())
    if determinant != EXPECTED:
        raise ArithmeticError(f"unexpected determinant {determinant}")
    print(f"PASS: augmented {size}-by-{size} determinant = {determinant} modulo {P}")


if __name__ == "__main__":
    main()
