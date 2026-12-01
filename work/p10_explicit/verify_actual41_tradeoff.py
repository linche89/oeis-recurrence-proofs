"""Compute order/degree profiles of left multiples of the supplied integer P41.

python verify_actual41_tradeoff.py
python verify_actual41_tradeoff.py --image-only --prime 998244353 --save52 c52.npz

This arithmetic test does not assume P41 annihilates A264947. The additional
sequence identity must be proved separately. --image-only skips the integer
certificate and computes the modular multiplier image at a new prime.

Proof of the characteristic-zero transfer. Write P=a_0+...+a_r S^r,
g=gcd(a_0, a_r(n+1)), and choose c modulo g using the unit pivot a_r.
The minor checks give the polynomial operator C=(S-c)P/g. For a rational
left multiplier of order k with polynomial product, its last coefficient
has denominator dividing both a_r(n+k) and prod_{j=0}^k a_0(n+j), by
the last and the forward triangular coefficient equations respectively.
The checked gcds leave only g(n+k-1) for k>0. Subtract a polynomial
multiple of S^(k-1)C to eliminate this coefficient; at k=0 the gcd is
constant. Hence P,C,SC,...,S^(k-1)C generate the full polynomial module.

The rows P,SP,...,S^k P have degree 844 and independent leading symbols
z^j top(P). Their maximum minor degree is (k+1)*844. The triangular
change to the preceding generators has determinant prod g(n+j)^(-1)
for 0<=j<k, so the sum of reduced row degrees is exactly 844+29k.
This holds in both fields. At any test degree d the rational nullity is
at most the modular nullity: apply a fixed number of leading-coefficient
pseudo-division steps by P to the candidate with unknown coefficients.
The resulting remainder conditions form an integer linear system whose
reduction is the same test over the prime field.

For a modular profile using only m and m+1, comparison at m-1 excludes
lower rational row degrees; comparison at m bounds the number of degree-m
rational rows by its modular value (predictable degree). Their exact fixed
sum then forces all counts to agree. If the modular degrees are all equal,
the minimum bound and fixed sum suffice. In particular k=32 gives a full
rank family of 33 rationally independent multiples of degree at most 54.
"""

import argparse
import gzip
import json
from collections import Counter
from math import gcd
from pathlib import Path

import numpy as np
from flint import fmpz, fmpz_poly, nmod_poly

from double import degv, pad, shift_rows, weak_popov
from verify_adjacent import TaylorShift, adjacent_data


def load_input(path):
    if str(path).endswith(".npy"):
        array = np.load(path, allow_pickle=True)
        rows = [fmpz_poly(list(map(int, row))) for row in array]
    else:
        with gzip.open(path, "rt", encoding="ascii") as stream:
            source = json.load(stream)
        if source["format"] != "A264947-operator-hex-v1":
            raise ValueError("unexpected input format")
        rows = [fmpz_poly([int(z,16) for z in row]) for row in source["coefficients"]]
    if (len(rows) != 42 or max(f.degree() for f in rows) != 844 or
            rows[0].degree() != 844 or rows[-1].degree() != 844 or
            gcd(*(int(f.content()) for f in rows)) != 1):
        raise ArithmeticError("expected a primitive (41,844) integer input with full-degree endpoints")
    return rows


def exact_adjacent(rows, bound):
    x = fmpz_poly([0,1])
    shifted = [f(x+1) for f in rows]
    g = rows[0].gcd(shifted[-1])
    g //= g.content()
    if g.degree() != 815 or rows[-1].gcd(g).degree() != 0:
        raise ArithmeticError("incorrect integer adjacent divisor or nonunit pivot")
    for j, row in enumerate(rows):
        before = shifted[j-1] if j else x*0
        _, rem = divmod(before*rows[-1]-shifted[-2]*row,g)
        if rem:
            raise ArithmeticError(f"nonzero adjacent minor at shift {j}")
    for i in [0, *range(2,bound+1)]:
        if rows[0].gcd(rows[-1](x+i)).degree() != 0:
            raise ArithmeticError(f"unexpected second collision at offset {i}")
    print(f"Integer adjacent divisor degree {g.degree()}, all minors divisible; "
          f"no other endpoint collision at offsets 0..{bound}.",flush=True)


def modular_bases(rows, prime, image_only):
    if not (3 < prime < 2**31 and fmpz(prime).is_prime()):
        raise ValueError("need an odd prime below 2^31")
    op = [nmod_poly([int(c)%prime for c in f],prime) for f in rows]
    if op[-1].degree() != 844 or op[0].degree() != 844:
        raise ValueError("input lost its leading degree")
    shift = TaylorShift(850,prime)
    g, c = adjacent_data(op,shift)
    if g.degree() != 815 or op[-1].gcd(g).degree() != 0:
        raise ValueError("incorrect modular adjacent divisor or nonunit pivot")
    bound = 11 if image_only else 64
    for i in [0, *range(2,bound+1)]:
        head = shift(op[-1],i) if i else op[-1]
        if op[0].gcd(head).degree() != 0:
            raise ValueError(f"extra modular collision at offset {i}")
    zero = op[0]*0
    adjacent = []
    for j in range(len(op)+1):
        earlier = shift(op[j-1]) if j else zero
        current = op[j] if j < len(op) else zero
        q, remainder = divmod(earlier-c*current, g)
        if remainder:
            raise ArithmeticError("failed adjacent Ore division")
        adjacent.append(q)
    bases = {1:weak_popov([op+[zero],adjacent],prime)}
    chain = [(1,1),(2,2),(4,4),(8,2),(10,1)]
    if not image_only:
        chain += [(8,8),(16,16),(32,32)]
    for j,k in chain:
        width = len(op)+j+k
        combined = pad(bases[j],width)+shift_rows(bases[k],j,shift,width)
        reduced = bases[j+k] = weak_popov(combined,prime)
        counts = Counter(degv(row) for row in reduced)
        if (len(reduced) != 1+j+k or max(counts)-min(counts) > 1 or
                sum(d*v for d,v in counts.items()) != 844+29*(j+k)):
            raise ArithmeticError(f"unexpected profile at modulus {prime}, k={j+k}")
        if not image_only or j+k == 11:
            print(f"p={prime} k={j+k} degree_counts={dict(sorted(counts.items()))}",flush=True)
    if not image_only:
        for label, poly in (("head",op[-1]),("tail",op[0])):
            roots = [n for n in range(4,30001) if not poly(n)]
            if roots:
                raise ArithmeticError(f"{label} vanishes at {roots[0]} modulo {prime}; "
                                      "use a different prime for this nonvanishing test")
        print(f"Both integer endpoints are nonzero for n=4..30000 by reduction modulo {prime}.")
    return bases[11]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input",type=Path,default=Path(__file__).with_name("actual41_primitive.json.gz"))
    parser.add_argument("--prime",type=int,default=998244353)
    parser.add_argument("--image-only",action="store_true")
    parser.add_argument("--save52",type=Path,help="save the degree-96 modular row in a new .npz")
    args = parser.parse_args()
    rows = load_input(args.input)
    if not args.image_only:
        exact_adjacent(rows,64)
    basis = modular_bases(rows,args.prime,args.image_only)
    if args.save52:
        short, = [row for row in basis if degv(row) == 96]
        array = np.array([[int(poly[i]) for i in range(97)] for poly in short], dtype=np.int64)
        scale = pow(int(array[-1,-1]),-1,args.prime)
        with args.save52.open("xb") as dest:
            np.savez(dest,p=args.prime,Y=array*scale%args.prime)


if __name__ == "__main__":
    main()
