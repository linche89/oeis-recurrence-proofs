"""Lower-bound heights of primitive common multiples consistent with saved V bases.

For integral Y = X L31 let T be its degree-D symbol in the shift and F the
primitive common symbol. If the top symbol of L31 is cP (P primitive), write
F=PG. Gauss's lemma yields T=c F Z and top(X)=G Z for integral Z. At every
retained prime, Z belongs to the image space for T/F since c is a unit.
The common pivot columns of this map determine each residue-basis combination.
A primitive Y is nonzero mod every prime, so the corresponding projected Z
is nonzero. Weighted congruences and certified Gram-Schmidt lengths bound
its norm from below. Mahler bounds or interval inversion of the convolution
Gram matrices then give lower bounds on the maximum coefficient heights.

    python certify_space_height.py --snapshot 22 --dimension 109 --delta 0.60
    python certify_space_height.py --snapshot 23 --toeplitz --gradual --dimension 103 121 --delta 0.70
"""

import argparse
from math import comb, gcd, isqrt, prod
from pathlib import Path
from time import perf_counter

import numpy as np
from flint import arb, arb_mat, ctx, fmpz_mat, fmpz_poly

from height_symbol import COMPS, mahler_witness, primitive_symbol
from project_rref import archives, center, crt_step, read_basis
from symbol_coordinates import quotient_graph, symbol_data


# Membership of the snapshots used for the first full-space certificates.
FIRST_21 = (2147481907, 2147481937, 2147481949, 2147481967, 2147481997,
            2147482021, 2147482063, 2147482081, 2147482091, 2147482093,
            2147482121, 2147482223, 2147482231, 2147482237, 2147482273,
            2147482291, 2147482327, 2147482343, 2147482349, 2147482361,
            2147482367)
SNAPSHOTS = {21: FIRST_21, 22: FIRST_21 + (2147481901,),
             23: FIRST_21 + (2147481901, 2147481899),
             24: FIRST_21 + (2147481901, 2147481899, 2147481893)}


def projected_spaces(files, order, symbol):
    profile = None
    pivots = None
    matrix = None
    modulus = 1
    for file in files:
        p = file[0]
        profile, _, rows = read_basis(file, order, profile)
        degree = profile[1]
        pivots, graph, _ = quotient_graph(rows, p, degree, symbol, pivots)
        if matrix is None:
            matrix = np.zeros(graph.shape, dtype=object)
        matrix = crt_step(matrix, modulus, graph, p)
        modulus *= p
    return pivots, center(matrix, modulus), modulus, profile


def convolution_limits(symbol, length, scale):
    """Upper-bounds (A^T A)^-1[j,j] after scaling by 2^(2*scale).

    A is the rectangular matrix of multiplication by symbol, so A^T A is
    positive definite Toeplitz. The shortest functional reading coefficient
    j of Z from AZ is the j-th row of (A^T A)^-1 A^T and has this squared norm.
    """
    coeff = list(map(int, symbol))
    corr = [sum(x*y for x,y in zip(coeff, coeff[k:])) for k in range(length)]
    with ctx.workprec(1536):
        gram = arb_mat(length, length, [corr[abs(i-j)] for i in range(length)
                                        for j in range(length)])
        inverse = gram.inv()
        bounds = []
        for j in range(length):
            diag = inverse[j,j]
            if not diag > 0 or not diag.is_finite():
                raise ArithmeticError("could not certify inverse Gram diagonal")
            upper = (diag * (1 << (2*scale))).upper().ceil().unique_fmpz()
            if upper is None:
                raise ArithmeticError("could not round the diagonal upper bound")
            bounds.append(int(upper))
    return bounds


def weighted_basis(graph, pivots, modulus, dimension, cov=None):
    r, width = graph.shape
    if not r < dimension <= width:
        raise ValueError(f"need rank {r} < projected dimension <= {width}")
    extra = [j for j in range(width) if j not in pivots and graph[:, j].any()]
    extra.sort(key=lambda j: (cov[j] if cov else min(j, width - 1 - j), j))
    indices = pivots + extra[:dimension-r]
    if len(indices) != dimension:
        raise ValueError("not enough live quotient coordinates")
    limits = [comb(width - 1, j) for j in indices]
    largest = max(limits)
    if cov:
        cap = max(cov[j] for j in indices).bit_length()
        weights = [1 << ((cap-cov[j].bit_length())//2) for j in indices]
    else:
        weights = [largest // c for c in limits]
    basis = fmpz_mat(dimension, dimension)
    for i in range(r):
        basis[i,i] = weights[i]
        for j in range(r, dimension):
            basis[i,j] = int(graph[i,indices[j]]) * weights[j]
    for j in range(r, dimension):
        basis[j,j] = modulus * weights[j]
    return basis, indices, weights, sum((w*c)**2 for w,c in zip(weights, limits))


def gram_lower(gram, precision):
    """Outward-rounded LDL of an exact Gram matrix; take a lower integer bound."""
    with ctx.workprec(precision):
        n = gram.nrows()
        a = [[arb(gram[i,j]) for j in range(i+1)] for i in range(n)]
        lower = None
        for j in range(n):
            d = a[j][j]
            if not d > 0:
                raise ArithmeticError("increase --precision")
            bound = d.lower().floor().unique_fmpz()
            if bound is None or bound <= 0:
                raise ArithmeticError("Gram pivot not resolved; increase --precision")
            lower = int(bound) if lower is None else min(lower, int(bound))
            for i in range(j+1,n):
                multiplier = a[i][j] / d
                for h in range(j+1,i+1):
                    a[i][h] -= multiplier * a[h][j]
        return lower


def checked_reduction(basis, graph, indices, weights, modulus, delta, gradual=False):
    """Check exact inclusion by the graph congruences and equality by index."""
    if gradual:
        from gradual_reduce import gradual_reduce
        reduced = gradual_reduce(basis, delta=delta)
    else:
        reduced = basis.lll(delta=delta)
    size = len(weights)
    r = graph.shape[0]
    expected_det = modulus**(size-r) * prod(weights)
    if abs(int(reduced.det())) != expected_det:
        raise ArithmeticError("reduced determinant differs from the lattice index")
    for i in range(size):
        unscaled = []
        for j,w in enumerate(weights):
            x,rem = divmod(int(reduced[i,j]),w)
            if rem:
                raise ArithmeticError("invalid scaled coefficient")
            unscaled.append(x)
        for j in range(r,size):
            predicted = sum(unscaled[h]*int(graph[h,indices[j]]) for h in range(r))
            if (predicted-unscaled[j]) % modulus:
                raise ArithmeticError("reduced basis row violates the graph")
    return reduced


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pattern", default=str(Path(__file__).with_name("V_p*.npz")))
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--primes", help="replay the exact comma-separated list printed by an earlier run")
    group.add_argument("--snapshot", choices=sorted(SNAPSHOTS), type=int, help="replay a saved November 29 snapshot")
    parser.add_argument("--min-prime", type=int, default=2, help="lower prime cutoff")
    parser.add_argument("--max-prime", type=int, help="upper prime cutoff")
    parser.add_argument("--order", type=int, default=662)
    parser.add_argument("--dimension", nargs="+", type=int, default=[91])
    parser.add_argument("--delta", type=float, default=0.75, help="LLL parameter; the certificate checks the output basis")
    parser.add_argument("--gradual", action="store_true", help="precondition the integral lattice in bit stages")
    parser.add_argument("--toeplitz", action="store_true", help="use inverse convolution Gram bounds")
    parser.add_argument("--precision", type=int, default=512)
    args = parser.parse_args()
    started = perf_counter()
    files = [file for file in archives(args.pattern) if file[0] >= args.min_prime
             and (args.max_prime is None or file[0] <= args.max_prime)]
    if args.primes or args.snapshot:
        requested = set(SNAPSHOTS[args.snapshot]) if args.snapshot else set(map(int, args.primes.split(",")))
        files = [file for file in files if file[0] in requested]
        if len(files) != len(requested):
            raise ValueError("a requested prime is unavailable")
    if not files:
        raise ValueError("no selected V bases")
    print("primes:", ",".join(str(p) for p,_ in files), flush=True)
    symbol, b_y = symbol_data()
    component = dict(COMPS)["31"]
    p31 = primitive_symbol(component)
    maxdeg = max(map(len,component)) - 1
    coeffs = [row[maxdeg] for row in component if len(row) > maxdeg]
    c = gcd(*coeffs)
    if not c or any(c % p == 0 for p,_ in files):
        raise ArithmeticError("nonunit symbol content")
    g, rem = divmod(fmpz_poly(symbol), p31)
    if rem or g.content() != 1:
        raise ArithmeticError("unexpected primitive quotient symbol")
    _, b_x = mahler_witness(g, 7)
    piv, graph, modulus, profile = projected_spaces(files, args.order, symbol)
    if profile[1] != 62:
        raise ValueError("expected V_62")
    print(f"rank={len(piv)} modulus_bits={modulus.bit_length()} "
          f"symbol_exponents={b_y},{b_x} c={c} prep_s={perf_counter()-started:.1f}", flush=True)
    scale_y = b_y+128
    scale_x = b_x+128
    cov_y = cov_x = None
    if args.toeplitz:
        cov_y = convolution_limits(symbol, graph.shape[1], scale_y)
        cov_x = convolution_limits(g, graph.shape[1], scale_x)
        print(f"certified convolution bounds after {perf_counter()-started:.1f}s", flush=True)
    for dim in args.dimension:
        start = perf_counter()
        basis, indices, weights, sq = weighted_basis(graph, piv, modulus, dim, cov_y)
        reduced = checked_reduction(basis, graph, indices, weights, modulus, args.delta, args.gradual)
        lower = gram_lower(reduced*reduced.transpose(), args.precision)
        # sqrt(lower/sq) <= M(Z), M(T)>2^b_y |c| M(Z).
        y = 1 + isqrt((lower * c**2 << (2*b_y)) // (sq * (args.order+1)))
        x = 1 + isqrt((lower << (2*b_x)) // (sq * (args.order+2-len(component))))
        if args.toeplitz:
            sq_y = sum(w*w*cov_y[j] for j,w in zip(indices,weights))
            sq_x = sum(w*w*cov_x[j] for j,w in zip(indices,weights))
            # These envelope inequalities are weak; round sqrt upward exactly.
            yn = lower * c**2 << (2*scale_y)
            xn = lower << (2*scale_x)
            y = max(y, 1+isqrt((yn-1) // (sq_y * (args.order+1))))
            x = max(x, 1+isqrt((xn-1) // (sq_x * (args.order+2-len(component)))))
        print(f"dimension={dim} required_Y_bits={y.bit_length()} required_X_bits={x.bit_length()} "
              f"reduction_check_s={perf_counter()-start:.1f}", flush=True)


if __name__ == "__main__":
    main()
