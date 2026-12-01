"""Complete the actual-sequence check after the separate exact Ore divisions.

Let Lambda (order 28) annihilate a22+a211 and let K (order 20) divide both
Lambda and P (order 41) on the right over Q(n). Assume the other three
periods are individually killed by P. The first eight observations of P on
the ordinary Lambda state at n=4 have rank eight, witnessed by a modular
minor below. Their common kernel therefore has dimension twenty over Q.
The twenty-dimensional K solution space belongs to this kernel, since
both Ore products specialize on this ray. Hence the actual pair belongs
to the K solution space as soon as its first eight P observations vanish.
Those eight vanish by direct integer evaluation on the total sequence
and the three separate component identities. This proves Pa=0 on n>=4.
Direct integer checks cover the earlier indices as well.
"""

import argparse
import sys
from pathlib import Path

import numpy as np
from flint import fmpz, fmpz_poly, nmod_mat


HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parents[1]/"solutions"/"P10_A264947"
sys.path.insert(0, str(PROBLEM/"code"/"independent"))
from probe_period_gcrd import fundamental, mod_dot, standard_values
from verify_euler_candidate import read_recurrence


def regular_endpoint(poly):
    coeffs = list(poly(fmpz_poly([100, 1])))
    if not (all(c > 0 for c in coeffs) or all(c < 0 for c in coeffs)):
        raise ArithmeticError("shift by 100 does not prove a strict sign on the tail")
    if any(not poly(n) for n in range(4, 100)):
        raise ArithmeticError("singular endpoint in the finite initial interval")


def check_state(candidate, mother, kernel):
    p, start, count = 998244353, 4, 8
    length = len(candidate)+count-1
    def frame(operator):
        coefficients = [[int(c)%p for c in f] for f in operator]
        lines = standard_values(coefficients, start, length-len(operator)+1, p)
        return fundamental(lines, p)
    state = frame(mother)
    small = frame(kernel)
    op = [[int(c)%p for c in f] for f in candidate]
    values = standard_values(op, start, count, p)
    observations = np.array([mod_dot(row, state[j:j+len(row)], p)
                             for j, row in enumerate(values)])
    matrix = nmod_mat(observations.tolist(), p)
    reduced, rank = matrix.rref()
    if rank != count:
        raise ArithmeticError("first eight residuals are dependent at the chosen prime")
    pivots = [next(k for k in range(matrix.ncols()) if reduced[j,k]) for j in range(rank)]
    determinant = nmod_mat(observations[:,pivots].tolist(), p).det()
    if not determinant:
        raise ArithmeticError("zero modular minor")
    # The first 28 terms are the coordinates of a state in the mother.
    # These checks independently relate the supplied K file to this same frame.
    kernel_initial = small[:len(mother)-1]
    if (np.any(mod_dot(observations, kernel_initial, p)) or
            not np.array_equal(mod_dot(state, kernel_initial, p), small)):
        raise ArithmeticError("K state does not realize the expected residual kernel")
    print(f"n={start}..{start+count-1}, p={p}, pivot columns (zero-based) {pivots}, "
          f"determinant {determinant}; K occupies the 20-dimensional kernel.")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cert-dir",type=Path,default=HERE)
    parser.add_argument("--candidate",type=Path,default=HERE/"actual41_primitive.json.gz")
    args=parser.parse_args()
    candidate = read_recurrence(args.candidate)
    mother = read_recurrence(args.cert_dir/"compact_pair28_primitive.json.gz")
    kernel = read_recurrence(args.cert_dir/"residual_pair_K20.json.gz")
    if [len(q)-1 for q in (candidate, mother, kernel)] != [41,28,20]:
        raise ArithmeticError("unexpected input orders")
    for poly in (mother[0], mother[-1], kernel[-1]):
        regular_endpoint(poly)
    print("Exact sign checks exclude all n>=4 roots of both Lambda28 endpoints and the K20 head.")
    check_state(candidate, mother, kernel)
    counts = {0: fmpz(1)}
    terms = PROBLEM/"certificates"/"independent_a264947_n1_80_exact.txt"
    for line in terms.read_text().splitlines():
        n, v = line.split()
        counts[int(n)] = fmpz(v)
    oeis = PROBLEM/"certificates"/"oeis_b264947.txt"
    reference = dict(map(int,line.split()) for line in oeis.read_text().splitlines() if line.strip())
    if any(counts[n] != reference[n] for n in range(1, 53)):
        raise ArithmeticError("the two initial-count tables disagree")
    for n in range(12):
        if sum(row(n)*counts[n+j] for j,row in enumerate(candidate)):
            raise ArithmeticError(f"nonzero exact initial P residual at {n}")
    print("Exact total residuals vanish for n=0..11; last scalar term used a(52).")


if __name__ == "__main__":
    main()
