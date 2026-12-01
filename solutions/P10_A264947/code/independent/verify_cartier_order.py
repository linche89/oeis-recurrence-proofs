"""Certify that A264947 has no eventual recurrence of order <= 29 over Q(n).

The digit transitions act on numerator coefficients of R/Q modulo p,
compressed by independent permutations of four rows and colors. Both
the zero and p-1 digit actions reach their stable images by the 390th
power. These powers repeat simultaneously at arbitrarily large exponents.
"""

import argparse
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from flint import nmod_mat


HERE = Path(__file__).resolve().parent
DIM = 390


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, choices=[5, 7], default=7)
    p = parser.parse_args().prime
    anchor, size, expected = {5:(4, 13, 1), 7:(-13, 30, 4)}[p]
    with TemporaryDirectory() as temporary:
        dest = Path(temporary)
        exe, datafile = dest / "cartier5.exe", dest / "transitions.bin"
        subprocess.run(["g++", "-O3", "-std=c++17", f"-DCARTIER_PRIME={p}", str(HERE / "cartier5_matrices.cpp"),
                        "-o", str(exe)], check=True)
        subprocess.run([str(exe), str(datafile)], check=True)
        data = np.fromfile(datafile, dtype=np.uint8).astype(np.int64)
    if len(data) != p*DIM*DIM + DIM or data.max() >= p:
        raise ValueError("unexpected transition data")
    matrices = data[:-DIM].reshape(p, DIM, DIM)
    seed = data[-DIM:]

    def low_digits(n, digits):
        v = seed
        for _ in range(digits):
            v = matrices[n % p] @ v % p
            n //= p
        if n:
            raise ValueError("too few digits")
        return v

    # The coefficient of the unit monomial is the first state coordinate.
    exact = HERE.parents[1] / "certificates" / "independent_a264947_n1_80_exact.txt"
    for line in exact.read_text().splitlines():
        n, a = map(int, line.split())
        if low_digits(n, 4)[0] != 24*a % p:
            raise ArithmeticError(f"diagonal and direct count disagree at n={n}")
    init = np.zeros(DIM, dtype=np.int64)
    init[0] = 1
    rows = [init]
    for t in range(1, size+1):
        rows.append(rows[t//p] @ matrices[t % p] % p)
    # For n = t*p^(4+DIM) + s, 0<=s<p^4, insert DIM zero digits
    # between the four low digits and t. For a negative low displacement,
    # borrow one from t, use the low digits of p^4+s, and insert p-1 digits.
    blocks = []
    offsets = range(anchor, anchor+size)
    for negative in (True, False):
        selected = [s for s in offsets if (s < 0) == negative]
        if not selected:
            continue
        cols = [low_digits(p**4+s if negative else s, 4) for s in selected]
        high = rows[:-1] if negative else rows[1:]
        digit = p-1 if negative else 0
        blocks.append((nmod_mat(np.array(high).tolist(), p) * nmod_mat(matrices[digit].tolist(), p)**DIM
                       * nmod_mat(np.array(cols).T.tolist(), p)).tolist())
    witness = nmod_mat(np.concatenate(blocks, axis=1).tolist(), p)
    determinant = int(witness.det())
    if determinant != expected:
        raise ArithmeticError(f"unexpected determinant {determinant}")
    print(f"PASS: {size}-by-{size} Cartier block determinant = {determinant} modulo {p}")


if __name__ == "__main__":
    main()
