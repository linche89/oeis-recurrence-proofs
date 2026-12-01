"""Exact top-symbol division and coordinate changes for modular operator spaces."""

from functools import lru_cache

import numpy as np
from flint import fmpz_poly, nmod_mat, nmod_poly

from height_symbol import COMPS, mahler_witness, primitive_symbol


@lru_cache(maxsize=1)
def symbol_data():
    common = fmpz_poly([1])
    for _, terms in COMPS:
        factor = primitive_symbol(terms)
        common = common // common.gcd(factor) * factor
    common = common // common.content()
    if common.leading_coefficient() < 0:
        common = -common
    return list(map(int, common)), mahler_witness(common, 7)[1]


def quotient_graph(rows, p, n_degree, coeffs, pivots=None):
    """Return (indices, Q_I^-1 Q, Q_I^-1) over F_p for original basis rows.

    In the archive column order the first coordinate of each shift is its
    highest power of n. Quotient coordinates in the result ascend in z-degree.
    The number of columns retains the theoretical quotient degree bound, so
    zero highest coefficients shift correctly under the Mahler bounds.
    """
    rank, ncols = rows.shape
    width, remainder = divmod(ncols, n_degree + 1)
    divisor = nmod_poly(coeffs, p)
    if remainder or not rank or divisor.degree() != len(coeffs)-1:
        raise ValueError(f"invalid symbol or rows modulo {p}")
    length = width - divisor.degree()
    if length < rank:
        raise ValueError(f"too few quotient coordinates modulo {p}")
    qrows = []
    for top in rows[:, ::n_degree+1][:, ::-1]:
        q, rem = divmod(nmod_poly(top.tolist(), p), divisor)
        if rem:
            raise ValueError(f"top symbol is not divisible by the common symbol modulo {p}")
        qrows.append([int(q[j]) for j in range(length)])
    if pivots is None:
        edge_order = sorted(range(length), key=lambda j: (min(j, length-1-j), j))
        ordered = nmod_mat([[r[j] for j in edge_order] for r in qrows], p)
        reduced, qrank = ordered.rref()
        if qrank != rank:
            raise ValueError(f"top-symbol map has rank {qrank}, expected {rank}, modulo {p}")
        pivots = [edge_order[next(j for j in range(length) if reduced[i,j])]
                  for i in range(rank)]
    pivots = list(map(int, pivots))
    if len(pivots) != rank or len(set(pivots)) != rank or not all(0 <= j < length for j in pivots):
        raise ValueError("invalid quotient information columns")
    pivot_matrix = nmod_mat([[r[j] for j in pivots] for r in qrows], p)
    if not pivot_matrix.det():
        raise ValueError(f"quotient information columns become singular modulo {p}")
    inverse = pivot_matrix.inv()
    graph = inverse * nmod_mat(qrows, p)
    return (pivots, np.array(graph.tolist(), dtype=np.int64),
            np.array(inverse.tolist(), dtype=np.int64))
