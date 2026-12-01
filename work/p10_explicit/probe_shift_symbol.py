"""Screen the top symbols of a shifted modular subspace before exporting full bases.

    python probe_shift_symbol.py --pattern "snap50/V_p*.npz" --order 669 --degree 61 --dimension 45

The height certificate is for primitive common multiples whose residues belong
to the constructed subspace at the fitting primes. A passing symbol requires
full operator reconstruction and exact component verification.
"""

import argparse
import math

import numpy as np

from convolution_metric import full_metric_pivots
from probe_shift_box import shifted_top
from project_rref import archives, center, combinations, crt_step, lift, read_basis, x_symbol_data
from quotient31 import load_components
from symbol_coordinates import quotient_graph, symbol_data
from verify661_local import X, endpoint_factor


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pattern", default="snap50/V_p*.npz")
    parser.add_argument("--order", type=int, default=669)
    parser.add_argument("--degree", type=int, default=61)
    parser.add_argument("--dimension", type=int, default=45)
    parser.add_argument("--holdout", type=int, default=2)
    parser.add_argument("--x-bits", type=int)
    parser.add_argument("--delta", type=float, default=.70)
    args = parser.parse_args()

    files = archives(args.pattern)
    if not 1 <= args.holdout < len(files):
        parser.error("need fitting and holdout primes")
    fit, hold = files[:-args.holdout], files[-args.holdout:]
    modulus = math.prod(p for p, _ in fit)
    budget = args.x_bits if args.x_bits is not None else modulus.bit_length()-64
    if budget < 1 or (1 << budget) - 1 > modulus//2:
        parser.error("X height budget must be positive and within the centered fit range")
    limit = (1 << budget) - 1
    symbol, _ = symbol_data()
    component = load_components()["31"]
    x_order = args.order - (len(component)-1)
    if endpoint_factor(component, x_order, X, None).degree() != 0:
        raise ValueError("integer quotient by L31 requires an additional denominator check")
    content, cofactor, exponent = x_symbol_data(symbol, component)
    divisor = [c * content for c in symbol]

    pivots, profile = None, None
    graphs = {}
    ranks = set()
    for p, path in files:
        profile, _, rows = read_basis((p, path), None, profile)
        width, degree, _ = profile
        kernel, top = shifted_top(rows, width, degree, p, args.order, args.degree)
        if not kernel.nrows() or top.rank() != kernel.nrows():
            raise ValueError(f"symbol map is not injective on a nonzero subspace modulo {p}")
        top_rows = np.array(top.tolist(), dtype=np.int64)[:, ::-1]
        pivots, graph, _ = quotient_graph(top_rows, p, 0, divisor, pivots)
        ranks.add(kernel.nrows())
        graphs[p] = graph
    if len(ranks) != 1:
        raise ValueError("different shifted-space dimensions across the input primes")
    rank = len(pivots)
    t = args.order - len(divisor) + 1
    if not rank < args.dimension <= t:
        parser.error("projection dimension must exceed the rank and leave interior coordinates")
    extra = [j for j in range(t+1) if j not in pivots]
    extra.sort(key=lambda j: (min(j, t-j), j))
    extra = extra[:args.dimension-rank]
    block = np.zeros((rank, len(extra)), dtype=object)
    prefix = 1
    for p, _ in fit:
        block = crt_step(block, prefix, graphs[p][:, extra], p)
        prefix *= p
    print(f"order={args.order} degree={args.degree} rank={rank} dimension={args.dimension} "
          f"fit={len(fit)} holdout={len(hold)} M_bits={modulus.bit_length()} X_budget={budget}",
          flush=True)
    hits = full_metric_pivots(center(block, modulus), modulus, limit, cofactor, exponent,
                              pivots+extra, t, x_order+1, delta=args.delta)
    # A true Z obeys these bounds since [n^deg(X)]X = +/- cofactor * Z.
    norm = math.isqrt((x_order+1)*limit**2) + 1
    caps = [math.comb(t,j)*norm >> exponent for j in range(t+1)]
    visible = np.array([cap <= modulus//2 for cap in caps])
    survivors = 0
    for x in hits:
        z = lift({p:x for p, _ in fit}, ((p,graphs[p]) for p, _ in fit), t+1)
        if any(abs(v) > cap for v,cap in zip(z,caps)):
            continue
        if any(not np.array_equal(z[visible] % p, combinations(x,graphs[p][:,visible],p))
               for p,_ in hold):
            continue
        survivors += 1
        print("surviving symbol pivot entries:",x,flush=True)
    print(f"reduced_rows_in_radius={len(hits)} holdout_checked_coordinates={sum(visible)} "
          f"surviving_symbols={survivors}", flush=True)


if __name__ == "__main__":
    main()
