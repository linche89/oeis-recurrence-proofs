"""Certify a coefficient-height lower bound on the archived (52,96) modular line.

The certificate uses small vectors of the dual congruence lattice. If x
reduces to the supplied projective line, every certified row z has z.x=0
mod M. Full rank forces at least one nonzero dot product on a nonzero
projection. Norm bounds then give H >= ceil(M / max_row_l1).
"""

import argparse
from pathlib import Path
from random import Random

import numpy as np
from flint import fmpz, fmpz_mat, nmod_mat


def certified_bound(directory, count, k, seed):
    files = sorted(directory.glob("c52_p*.npz"), reverse=True)
    if not 1 <= count <= len(files) or not 1 <= k < 5141:
        raise ValueError("insufficient images or invalid dimension")
    indices = Random(seed).sample(range(5140), k)
    first, *others = files[:count]
    modulus = 1
    residues = [0]*k
    for path in [first, *others]:
        with np.load(path, allow_pickle=False) as image:
            p, a = int(image["p"]), image["Y"]
            if (path.stem != f"c52_p{p}" or not fmpz(p).is_prime() or p <= 2
                    or a.shape != (53,97) or a.dtype.kind not in "iu"
                    or a[-1,-1] != 1 or a.min() < 0 or a.max() >= p):
                raise ValueError(f"invalid normalized image in {path}")
            inverse = pow(modulus, -1, p)
            for j, index in enumerate(indices):
                residues[j] += modulus * (((int(a.flat[index])-residues[j])*inverse) % p)
            modulus *= p
    dual = fmpz_mat(k+1,k+1)
    dual[0,0] = modulus
    for i, residue in enumerate(residues, 1):
        dual[i,0] = -residue
        dual[i,i] = 1
    rows = dual.lll(delta=0.85)
    largest = 0
    for i in range(k+1):
        z = [int(rows[i,j]) for j in range(k+1)]
        if (z[0]+sum(u*v for u,v in zip(z[1:],residues))) % modulus:
            raise ArithmeticError("dual congruence failed")
        largest = max(largest, sum(map(abs,z)))
    if nmod_mat([[int(rows[i,j])%2 for j in range(k+1)] for i in range(k+1)],2).rank() != k+1:
        raise ArithmeticError("could not certify independence of the dual vectors")
    # If every projected entry (including the pivot) is zero, all full
    # entries are multiples of M. A nonzero lift then has H >= M.
    bound = (modulus + largest-1)//largest
    print(f"primes={count} first={first.name} last={files[count-1].name} "
          f"modulus_bits={modulus.bit_length()} k={k} seed={seed} "
          f"required_coefficient_bits={bound.bit_length()}", flush=True)
    return bound


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path(__file__).with_name("img52"))
    parser.add_argument("--count", type=int, required=True)
    parser.add_argument("--k", type=int, default=12)
    parser.add_argument("--seed", type=int, default=264947)
    args = parser.parse_args()
    certified_bound(args.directory,args.count,args.k,args.seed)
