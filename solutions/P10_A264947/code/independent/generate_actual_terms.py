"""Generate genuine A264947 residues at a regular prime from the exact count prefix.

Run python generate_actual_terms.py --prime 1000000007 --last 100000 --output terms.npy
The saved int64 array is indexed by n, starting at zero. The calculation uses
the certified original five recurrences, both balanced Mellin recurrences,
and the characteristic-zero rank-406 upper bound of the original observations.

Why the output is the reduction of the particular counting sequence:

* On the ordered torus of verify_component_values.py, b_i lambda_i^n is
  g_n(lambda_i)/p'(lambda_i) for n >= 1, with integral polynomial g_n.
  Multiplication by disc(p)^4 clears every root-derivative denominator of
  each quartic orbit sum. The numerator is symmetric in the roots and hence
  integral in the coefficients and weights. In the three ratio variables the
  discriminant is x^7 y^2 times an integral polynomial of constant 16.
  Taylor coefficient extraction and the factor 1/24 therefore place every
  actual component term in Z[1/6]; reduction exists for every prime > 3.
* The actual states consequently satisfy both sets of recurrence equations
  modulo p. Equal ranks of the early seed block and the constrained
  406-row block prove that any modular solution fitted to those seeds agrees
  with the actual output on all 406 rows. The fitted components themselves
  may differ from the actual components.
* The first 406 original observation rows have a unit minor modulo p. Over
  Q all later rows are in their span by the universal rank certificate.
  At n=4, every regular later row is still in the span over Z localized at p:
  its row coordinates are solved on the same unit minor. Thus matching the
  first 406 outputs forces every output on the requested regular interval,
  even after the finite constrained bootstrap has finished.
"""

import argparse
import gzip
import json
from pathlib import Path
from time import perf_counter

import numpy as np
from flint import fmpz, nmod_mat


CERT = Path(__file__).resolve().parents[2] / "certificates"
DATA = CERT / "research" / "continuation_10_14"
START, RANK = 4, 406
LABELS = ("4", "31", "22", "211", "1111")
RADIX = 1 << 15


def read_terms(path):
    return {int(n): int(v) for n, v in (line.split() for line in path.read_text().splitlines())}


def coefficients(rows, p, base=10):
    array = np.zeros((len(rows), max(map(len, rows))), dtype=np.int64)
    for j, row in enumerate(rows):
        array[j, :len(row)] = [int(str(v), base) % p for v in row]
    return array


def evaluated(matrix, start, count, p):
    n = (np.arange(start, start+count, dtype=np.int64) % p)[:, None]
    values = np.zeros((count, len(matrix)), dtype=np.int64)
    for column in matrix.T[::-1]:
        values = (values*n + column) % p
    return values


def dot(row, values, p):
    if len(row)*(p-1)**2 < 2**63:
        return (row @ values) % p
    # p < 2^31; a row has at most 253 entries in each multiplication.
    low = ((row % RADIX) @ values) % p
    high = ((row // RADIX) @ values) % p
    return (low + RADIX*high) % p


def propagate(matrix, initial, length, p):
    r = len(matrix)-1
    states = np.empty((length, *initial.shape[1:]), dtype=np.int64)
    states[:r] = initial
    for off in range(0, length-r, 2048):
        lines = evaluated(matrix, START+off, min(2048, length-r-off), p)
        for i, row in enumerate(lines, off):
            head = int(row[-1])
            if not head:
                raise ValueError(f"singular order-{r} component at n={START+i} modulo {p}")
            states[i+r] = -pow(head,-1,p)*dot(row[:-1], states[i:i+r], p) % p
    return states


def modmat(array, p):
    return nmod_mat(array.tolist(), p)


def pivots(matrix):
    reduced, rank = matrix.rref()
    return [next(j for j in range(matrix.ncols()) if reduced[i,j]) for i in range(rank)]


def generate(p, last):
    if not (3 < p < 2**31 and fmpz(p).is_prime() and last >= 80):
        raise ValueError("need a prime in (3, 2^31) and last >= 80")
    direct = read_terms(CERT / "independent_a264947_n1_80_exact.txt")
    spec = json.loads((DATA / "global10" / "recurrence_spec.json").read_text())
    matrices = {v["label"]: coefficients(v["coefficients"], p) for v in spec["components"]}
    if [len(matrices[k])-1 for k in LABELS] != [5,253,12,145,1]:
        raise ArithmeticError("unexpected component orders")
    windows, cut, kernels = [], [], []
    for label in LABELS:
        original = matrices[label]
        r = len(original)-1
        window = propagate(original, np.eye(r,dtype=np.int64), RANK, p)
        windows.append(window)
        if label in ("31", "211"):
            with gzip.open(CERT / f"type{label}_balanced_mellin.json.gz", "rt") as stream:
                alternate = coefficients(json.load(stream)["recurrence"], p, 16)
            order = len(alternate)-1
            lines = evaluated(alternate, START, RANK-order, p)
            restrictions = [dot(row,window[i:i+order+1],p) for i,row in enumerate(lines)]
            null, dim = nmod_mat(np.array(restrictions).tolist(),p).nullspace()
            kernel = np.array(null.tolist(),dtype=np.int64)[:,:dim]
            cut.append(np.array((modmat(window,p)*modmat(kernel,p)).tolist(),dtype=np.int64))
        else:
            kernel = np.eye(r,dtype=np.int64)
            cut.append(window)
        kernels.append(kernel)
    # A unit 406-minor at this start, together with generic rank 406,
    # proves those rows determine all outputs throughout every regular window.
    if modmat(np.column_stack(windows),p).rank() != RANK:
        raise ArithmeticError("no unit 406-minor at bootstrap start")
    visible = np.column_stack(cut)
    fit = visible[:64]   # use n=4..67 and reserve the remaining exact counts
    cols = pivots(modmat(fit,p))
    if len(cols) != modmat(visible,p).rank():
        raise ArithmeticError("the short exact prefix does not determine all 406 outputs")
    rows = pivots(modmat(fit[:,cols],p).transpose())
    rhs = nmod_mat([[direct[START+j] % p] for j in rows], p)
    coeff = modmat(fit[np.ix_(rows,cols)],p).solve(rhs)
    coords = np.zeros(visible.shape[1],dtype=np.int64)
    coords[cols] = np.array(coeff.tolist(),dtype=np.int64).ravel()

    ans = np.zeros(last+1,dtype=np.int64)
    ans[:START] = [1] + [direct[i] % p for i in range(1, START)]
    off = 0
    for label, kernel in zip(LABELS,kernels):
        dim = kernel.shape[1]
        initial = dot(coords[off:off+dim], kernel.T, p)
        off += dim
        length = max(last+1-START, len(initial))
        ans[START:] = (ans[START:] + propagate(matrices[label],initial,length,p)[:last+1-START]) % p
    if any(int(ans[n]) != v % p for n, v in direct.items()):
        raise ArithmeticError("mismatch against independent exact count")
    archives = {65521:"terms_mod_65521_extended.txt",1000000007:"terms_mod_1000000007.txt"}
    if p in archives:
        known = read_terms(DATA / "combinatorics10" / archives[p])
        if any(int(ans[n]) != v % p for n, v in known.items() if n <= last):
            raise ArithmeticError("mismatch against archived combinatorial modular counts")
    print(f"p={p} n=0..{last} reduced block dimensions={[k.shape[1] for k in kernels]} "
          f"observed rank={len(cols)}",flush=True)
    return ans


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, required=True)
    parser.add_argument("--last", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    start = perf_counter()
    values = generate(args.prime, args.last)
    np.save(args.output, values,allow_pickle=False)
    print(f"saved {args.output}, elapsed {perf_counter()-start:.2f}s")
