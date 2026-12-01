"""Which component solution spaces can be omitted when representing A264947?

Run python verify_drop_one.py with NumPy and python-flint. In the window
1000..1419 each column is a fundamental component solution. Append the
actual counts modulo 65521. A rank exceeding the characteristic-zero
upper bound for the columns alone proves nonmembership in their span.
The order-four B,C right-factor inclusions are the exact identities in
the accompanying component certificates.
"""

import json
from pathlib import Path

import numpy as np
from flint import fmpz_poly, nmod_mat, nmod_poly


DATA = (Path(__file__).resolve().parents[2] / "certificates" / "research" /
        "continuation_10_14")
PRIME, START, LENGTH = 65521, 1000, 420
ORDERS = {"4": 5, "31": 253, "22": 12, "211": 145, "1111": 1}


def polynomials(rows):
    return [fmpz_poly(list(map(int, row))) for row in rows]


def integer_modes(components):
    n = fmpz_poly([0, 1])
    one = fmpz_poly([1])
    # The first-order D=S-U/V supplies a common solution to B and C.
    u = fmpz_poly([126, 149, 84, 16])
    v = fmpz_poly([45, 29, 36, 16])
    for path in (DATA / "global10" / "common_211_31_order4.json",
                 DATA / "combinatorics10" / "common_22_211_order4.json"):
        rows = polynomials(json.loads(path.read_text(encoding="utf-8"))["coefficients"])
        if len(rows) != 5:
            raise ArithmeticError("expected an order-four common right factor")
        # Verify sum_j b_j(n) prod_{i<j} U(n+i)/V(n+i)=0 exactly.
        suffix = [one] * 5
        for j in range(3, -1, -1):
            suffix[j] = suffix[j+1] * v(n+j)
        prefix, total = one, one*0
        for j, b in enumerate(rows):
            total += b * prefix * suffix[j]
            prefix *= u(n+j)
        if total:
            raise ArithmeticError(f"common first-order mode failed for {path.name}")
    if components["1111"] != [3*one, one] or sum(
            (-3)**j*b for j, b in enumerate(components["211"])):
        raise ArithmeticError("type 211 did not absorb the geometric mode")


def fundamental_window(rows):
    r = len(rows) - 1
    if r * (PRIME - 1)**2 >= 2**63:
        raise ArithmeticError("dot product exceeds the int64 bound")
    coefficients = [nmod_poly(list(map(int, b)), PRIME) for b in rows]
    out = np.zeros((LENGTH, r), dtype=np.int64)
    out[:r] = np.eye(r, dtype=np.int64)
    for j in range(LENGTH-r):
        values = [int(c(START+j)) for c in coefficients]
        if not values[-1]:
            raise ArithmeticError("singular specialization")
        out[j+r] = (-pow(values[-1], -1, PRIME)
                    * ((values[:-1] @ out[j:j+r]) % PRIME)) % PRIME
    return out


def rank(matrix):
    return nmod_mat(matrix.shape[0], matrix.shape[1], matrix.ravel().tolist(), PRIME).rank()


def main():
    spec = DATA / "global10" / "recurrence_spec.json"
    components = {record["label"]: polynomials(record["coefficients"])
                  for record in json.loads(spec.read_text(encoding="utf-8"))["components"]}
    if {k: len(v)-1 for k, v in components.items()} != ORDERS:
        raise ArithmeticError("unexpected component orders")
    integer_modes(components)
    windows = {k: fundamental_window(v) for k, v in components.items()}
    terms_file = DATA / "combinatorics10" / "terms_mod_65521_extended.txt"
    terms = dict(tuple(map(int, line.split())) for line in terms_file.read_text().splitlines())
    actual = np.array([terms[i] % PRIME for i in range(START, START+LENGTH)], dtype=np.int64)
    # B links types 31 and 211, C links 22 and 211, and S+3 links 211
    # and 1111. These paired kernels are independent by their distinct
    # projections away from 211. When 211 is absent, pair the D mode
    # between 31 and 22 instead.
    defects = {"4": 4+4+1, "31": 4+1, "22": 4+1, "211": 1}
    for omitted, defect in defects.items():
        matrix = np.column_stack([W for k, W in windows.items() if k != omitted])
        upper = sum(r for k, r in ORDERS.items() if k != omitted) - defect
        before, after = rank(matrix), rank(np.column_stack([matrix, actual]))
        if (before, after) != (upper, upper+1):
            raise ArithmeticError(f"rank certificate failed for omission of {omitted}")
        print(f"omit {omitted}: rational upper {upper}, modular ranks {before} and {after}")
    matrix = np.column_stack([W for k, W in windows.items() if k != "1111"])
    before, after = rank(matrix), rank(np.column_stack([matrix, actual]))
    if (before, after) != (406, 406):
        raise ArithmeticError("geometric redundancy check failed")
    print("omit 1111: exact right factor S+3 of L211, modular ranks 406 and 406")


if __name__ == "__main__":
    main()
