"""Test polynomial right quotients in one stored modular operator space.

    python check_polynomial_quotient.py V_p2147482367.npz --component 22

For a candidate Y and a right factor L of order s, the equations at shifts
t=r,...,s determine the coefficients q_(t-s) of a polynomial quotient in
descending order. Taking the polynomial quotient at each step is linear
over F_p even when the remainder is nonzero. Collecting these remainders on
the stored basis gives necessary linear tests on its combination coefficients.
Full rank rules out every nonzero polynomial multiple in the supplied space.
Partial rank gives an upper bound on the dimension of the surviving space.
"""

import argparse
from pathlib import Path

import numpy as np
from flint import fmpz, nmod_mat, nmod_poly

from project_rref import read_basis
from verify661_local import load_components


def check(path, component, max_steps, order):
    with np.load(path, allow_pickle=False) as data:
        p = int(data["p"])
    if not fmpz(p).is_prime():
        raise ValueError("archive modulus must be prime")
    profile, _, basis = read_basis((p, path), order)
    powers = profile[1] + 1
    rank = len(basis)
    # In the RREF file both axes descend; the Ore coefficients below ascend.
    rows = basis.reshape(rank, -1, powers)[:, ::-1, ::-1]
    r = rows.shape[1] - 1
    op = [nmod_poly([int(a) % p for a in b], p) for b in component]
    s = len(op) - 1
    if not op[-1] or op[-1].degree() != component[-1].degree():
        raise ValueError("right factor loses its leading shift or head degree")
    print(f"p={p} ambient_rank={rank} order_cap={r} factor_order={s}")
    if r < s:
        print("Nonzero polynomial multiple excluded by order.")
        return
    constraints = [[] for _ in range(rank)]
    quotients = {}
    for step in range(min(max_steps, r-s+1)):
        t = r-step
        j = t-s
        lead = op[s](nmod_poly([j, 1], p))
        rhs = [nmod_poly(row[t].tolist(), p) for row in rows]
        for h in range(j+1, min(t, r-s)+1):
            factor = op[t-h](nmod_poly([h, 1], p))
            for i, q in enumerate(quotients[h]):
                rhs[i] -= q*factor
        qs = []
        for i, f in enumerate(rhs):
            q, rem = divmod(f, lead)
            qs.append(q)
            constraints[i].extend(int(rem[k]) for k in range(lead.degree()))
        quotients[j] = qs
        constraint_rank = nmod_mat(constraints, p).rank() if constraints[0] else 0
        print(f"through_shift={t} constraint_rank={constraint_rank}/{rank}")
        if constraint_rank == rank:
            print("All nonzero polynomial multiples excluded on this modular space.")
            return
    print(f"Upper bound on dimension after these necessary tests: {rank-constraint_rank}")


def main():
    components = load_components()
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--component", default="22", choices=components)
    parser.add_argument("--steps", type=int, default=8)
    parser.add_argument("--order", type=int, help="optional upper bound on the order of Y")
    args = parser.parse_args()
    if args.steps <= 0:
        parser.error("--steps must be positive")
    check(args.archive, components[args.component], args.steps, args.order)


if __name__ == "__main__":
    main()
