"""Search canon.py V_*.npz bases for short primitive integer operators.

    python project_rref.py --order 661 --k 99 --height-bits 1380 --out candidate.npy
    python project_rref.py --order 661 --symbol --k 40 --height-bits 1750 --out sym.npy
    python project_rref.py --symbol --k 64 --x-bits 1100 --x-out X.npy --out Y.npy

The inference modulus excludes the last --holdout primes in ascending numerical
order. The default output holds a modularly screened candidate in ascending
(shift, power) order. With --x-out, lift the integral right quotient by L31,
then multiply over the integers and perform all five checks before writing.
This mode permits H(Y) above M/2 and uses --height-bits as an optional extra
cap on the expanded Y. The centered lift range applies to --x-bits.
"""

import argparse
import glob
import math
import random
from pathlib import Path

import numpy as np
from flint import fmpz, fmpz_mat


def archives(pattern):
    found = {}
    for filename in glob.glob(pattern):
        with np.load(filename, allow_pickle=False) as data:
            p = int(data["p"])
        if p in found or not (2 <= p < 2**31 and fmpz(p).is_prime()):
            raise ValueError(f"{filename}: expected a distinct prime below 2^31")
        found[p] = filename
    return sorted(found.items())


def read_basis(file, order, profile=None, head_degree=None):
    p, filename = file
    with np.load(filename, allow_pickle=False) as data:
        degree, width = int(data["D"]), int(data["W"])
        rows = data["R"]
    if not (degree >= 0 and width > 0 and rows.ndim == 2 and len(rows)
            and rows.shape[1] == width * (degree + 1)):
        raise ValueError(f"{filename}: invalid basis dimensions")
    if rows.dtype.kind not in "iu" or np.min(rows) < 0 or np.max(rows) >= p:
        raise ValueError(f"{filename}: invalid residues")
    pivots = np.argmax(rows != 0, axis=1)
    if (np.any(np.diff(pivots) <= 0)
            or not np.array_equal(rows[:, pivots], np.eye(len(rows), dtype=np.int64))):
        raise ValueError(f"{filename}: R is not a full-rank RREF")
    signature = (width, degree, tuple(pivots))
    if profile is not None and profile != signature:
        raise ValueError(f"{filename}: dimensions or RREF pivots differ")
    if order is None:
        order = width - 1
    if not 0 <= order < width:
        raise ValueError(f"{filename}: order cap must lie between 0 and {width-1}")
    start = (width - 1 - order) * (degree + 1)
    if head_degree is None:
        head_degree = degree
    if not 0 <= head_degree <= degree:
        raise ValueError(f"{filename}: head degree cap outside [0,{degree}]")
    first = int(np.searchsorted(pivots, start + degree - head_degree))
    if first == len(rows):
        raise ValueError(f"{filename}: zero space under this order cap")
    return signature, pivots[first:] - start, rows[first:, start:].astype(np.int64, copy=False)


def sample_columns(rows, pivots, degree, number, rng):
    active = np.any(rows != 0, axis=0)
    active[pivots] = False
    width = rows.shape[1] // (degree + 1)
    eligible = np.flatnonzero(active)
    blocks = eligible // (degree + 1)
    interior = eligible[(blocks > 0) & (blocks < width - 1)]
    if len(interior) >= number:
        eligible = interior
    if len(eligible) < number:
        raise ValueError(f"need {number} distinct projection and probe columns, have {len(eligible)}")
    # Balance samples across both shift and degree. Skip endpoint polynomials
    # whenever interiors alone suffice, as heads can have forced factors.
    buckets = {}
    for j in eligible.tolist():
        block, power = divmod(j, degree + 1)
        key = (8 * block // width, 4 * power // (degree + 1))
        buckets.setdefault(key, []).append(j)
    for bucket in buckets.values():
        rng.shuffle(bucket)
    selected = []
    while len(selected) < number:
        keys = list(buckets)
        rng.shuffle(keys)
        for key in keys:
            selected.append(buckets[key].pop())
            if not buckets[key]:
                del buckets[key]
            if len(selected) == number:
                break
    return selected


def crt_step(values, modulus, residues, prime):
    inverse = pow(modulus % prime, -1, prime)
    correction = ((residues - values % prime) * inverse) % prime
    return values + modulus * correction


def center(values, modulus):
    return np.where(values > modulus // 2, values - modulus, values)


def combinations(pivots, basis, p):
    # One modular reduction per term keeps the int64 intermediate < 2^62+p.
    values = np.zeros(basis.shape[1], dtype=np.int64)
    for x, row in zip(pivots, basis):
        scale = int(x) % p
        if scale:
            values = (values + scale * row) % p
    return values


def reduced_pivots(a, modulus, max_abs, limits=None, *, staged=False, delta=0.99):
    rank, k = a.shape
    dim = rank + k
    if limits is None:
        limits = [max_abs] * dim
        weights = [1] * dim
    else:
        if not any(limits[:rank]):
            return []
        # Round H_max/H_j to a power of two. An exact zero bound receives
        # enough weight to exceed the Euclidean radius of the target box.
        bits = max(limits).bit_length()
        zero_weight = 1 << (bits + (dim.bit_length() + 1) // 2)
        weights = [(1 << (bits - h.bit_length())) if h else zero_weight for h in limits]
    basis = fmpz_mat(dim, dim)
    for i in range(rank):
        basis[i, i] = weights[i]
        for j in range(k):
            basis[i, rank + j] = int(a[i, j]) * weights[rank + j]
    for j in range(k):
        basis[rank + j, rank + j] = modulus * weights[rank + j]
    if staged:
        from gradual_reduce import gradual_reduce
        reduced = gradual_reduce(basis, delta=delta)
    else:
        reduced = basis.lll(delta=delta)
    ordered = []
    for i in range(dim):
        weighted = [int(reduced[i, j]) for j in range(dim)]
        row = [v // w for v, w in zip(weighted, weights)]
        if any(row[:rank]) and all(abs(v) <= h for v, h in zip(row, limits)):
            ordered.append((max(map(abs, weighted)), row[:rank]))
    return [x for _, x in sorted(ordered)]


def lift(coordinates, primes_and_bases, count):
    values = np.zeros(count, dtype=object)
    modulus = 1
    for p, rows in primes_and_bases:
        values = crt_step(values, modulus, combinations(coordinates[p], rows, p), p)
        modulus *= p
    return center(values, modulus)


def save_candidate(full, fit, hold, raw_rows, pivots, degree, output):
    content = math.gcd(*map(int, full))
    if not content:
        return False
    if next(v for v in full if v) < 0:
        content = -content
    full //= content
    # Division by a nonunit mod a fit prime requires rechecking that prime.
    for file in hold + [file for file in fit if content % file[0] == 0]:
        p = file[0]
        actual = np.array(full % p, dtype=np.int64)
        if not np.array_equal(actual, combinations(actual[pivots], raw_rows(file), p)):
            print(f"candidate rejected by p={p}", flush=True)
            return False
    grid = full.reshape(-1, degree + 1)[::-1, ::-1]
    order = int(np.flatnonzero(np.any(grid != 0, axis=1))[-1])
    print(f"primitive candidate passes modular checks, order={order}, "
          f"height={int(max(map(abs, full))).bit_length()} bits", flush=True)
    if output:
        with output.open("xb") as dest:
            np.save(dest, grid[:order + 1], allow_pickle=True)
        print(f"saved {output}", flush=True)
    return True


def denominator_scales(trial, modulus, max_abs):
    # A primitive integer quotient symbol may have only a rational preimage.
    # Its denominator becomes a one-dimensional reconstruction in raw coordinates.
    yield 1
    values = [v for v in trial if v][:12]
    if values:
        candidates = reduced_pivots(np.array([values], dtype=object), modulus, max_abs)
        yield from sorted({abs(row[0]) for row in candidates if abs(row[0]) > 1})


def x_symbol_data(symbol, component):
    from flint import fmpz_poly
    from height_symbol import mahler_witness

    degree = max(pol.degree() for pol in component)
    top = fmpz_poly([pol[degree] for pol in component])
    content = int(top.content())
    cofactor, rem = divmod(fmpz_poly(symbol), top // content)
    if rem:
        raise ValueError("L31 primitive top symbol does not divide the common symbol")
    if cofactor.leading_coefficient() < 0:
        cofactor = -cofactor
    exponent = mahler_witness(cofactor, 7)[1] if cofactor.degree() else 0
    return content, cofactor, exponent


def toeplitz_bounds(factor, length, exponent, width, height):
    from certify_space_height import convolution_limits

    scale = exponent + 128
    diagonal = convolution_limits(factor, length, scale)
    return [math.isqrt(width * height**2 * entry) >> scale for entry in diagonal]


def try_integer_quotient(x, symbol_bases, raw_rows, pivots, fit, hold, degree,
                         x_limit, y_limit, args, components):
    from quotient31 import check_product, integer_rows, ore_product, quotient_image
    from quotient31 import rectangular

    component = components["31"]
    def image(file, edges):
        p = file[0]
        coefficients = combinations(x, symbol_bases[p][1], p)
        y = combinations(coefficients, raw_rows(file), p).reshape(1, -1, degree+1)
        return quotient_image(y[:, ::-1, ::-1], component, p, edges)[1][0]

    def combined(edges):
        values, modulus = 0, 1
        for file in fit:
            p = file[0]
            residues = image(file, edges).astype(object)
            values = crt_step(values, modulus, residues, p)
            modulus *= p
        return values, modulus

    # Divide only one linear combination at each prime. Use four shifts
    # at either end to screen scales before the full right division.
    edges, modulus = combined(4)
    probes = list(center(edges.ravel(), modulus))
    random.Random(args.seed).shuffle(probes)

    def scales():
        yield from denominator_scales(probes, modulus, x_limit)
        # An integer information set of the symbol can be the image of a
        # rational X. Choosing an actual X coordinate as denominator bounds
        # the unknown anchor by H(X), even when the original scale is larger.
        anchor = next((int(v) for v in probes if math.gcd(v, modulus) == 1), None)
        if anchor is not None:
            inverse = pow(anchor, -1, modulus)
            ratios = [int(v)*inverse % modulus for v in probes if v != anchor]
            for numerator in denominator_scales(ratios, modulus, x_limit):
                yield numerator * inverse % modulus

    full = None
    seen = set()
    for scale in scales():
        if scale in seen:
            continue
        seen.add(scale)
        if max(map(abs, center((scale * edges.ravel()) % modulus, modulus))) > x_limit:
            continue
        if full is None:
            full, _ = combined(None)
        candidate = center((full * scale) % modulus, modulus)
        if not candidate.any() or max(map(abs, candidate.flat)) > x_limit:
            continue
        rows = integer_rows(candidate)
        content = math.gcd(*map(int, candidate.flat))
        if rows[-1].leading_coefficient() * component[-1].leading_coefficient() < 0:
            content = -content
        rows = [q // content for q in rows]
        product = ore_product(rows, component)
        grid = rectangular(product)
        if y_limit is not None and max(map(abs, grid.flat)) > y_limit:
            continue
        # Membership of the complete XL31 in an independent RREF checks
        # every quotient coordinate, as right multiplication is injective.
        for file in hold + [file for file in fit if content % file[0] == 0]:
            p = file[0]
            basis = raw_rows(file)
            width = basis.shape[1] // (degree + 1)
            if grid.shape[0] > width or grid.shape[1] > degree+1:
                break
            residues = np.zeros((width, degree+1), dtype=np.int64)
            residues[:grid.shape[0], :grid.shape[1]] = grid % p
            actual = residues[::-1, ::-1].ravel()
            if not np.array_equal(actual, combinations(actual[pivots], basis, p)):
                break
        else:
            try:
                check_product(product, rows, components)
            except ValueError as err:
                print(f"integer quotient failed exact verification: {err}", flush=True)
                continue
            with args.x_out.open("xb") as dest:
                np.save(dest, rectangular(rows), allow_pickle=True)
            if args.out:
                with args.out.open("xb") as dest:
                    np.save(dest, grid, allow_pickle=True)
            print(f"saved verified integer right quotient to {args.x_out}", flush=True)
            return True
    return False


def run(args):
    files = archives(args.pattern)
    if not 1 <= args.holdout < len(files):
        raise ValueError(f"found {len(files)} basis archives, need fit and holdout primes")
    if min(args.k, args.probe, args.margin) < 1:
        raise ValueError("k, probe and margin must be positive")
    if not 0.51**2 < args.lll_delta < 1:
        raise ValueError("LLL delta must lie strictly between eta squared (0.51^2) and 1")
    outputs = [path for path in (args.out, args.quotient_out, args.x_out) if path is not None]
    for output in outputs:
        if output is not None and (output.suffix != ".npy" or output.exists()):
            raise ValueError(f"output must be a new .npy file: {output}")
    if not args.symbol and (args.quotient_out or args.symbol_bits or args.x_out):
        raise ValueError("quotient options require --symbol")
    if args.x_bits is not None and not args.x_out:
        raise ValueError("--x-bits requires --x-out")
    if (args.toeplitz or args.full_metric) and not args.x_out:
        raise ValueError("--toeplitz and --full-metric require --symbol --x-out")
    if args.full_metric and args.symbol_bits:
        raise ValueError("--symbol-bits does not cap the full convolution metric; omit it for --full-metric")
    if len(set(outputs)) != len(outputs):
        raise ValueError("outputs must have distinct names")
    fit, hold = files[:-args.holdout], files[-args.holdout:]
    profile, pivots, first_rows = read_basis(fit[0], args.order, head_degree=args.head_degree)
    _, degree, _ = profile
    rank, count = first_rows.shape

    def raw_rows(file):
        return read_basis(file, args.order, profile, args.head_degree)[2]

    modulus = math.prod(p for p, _ in fit)
    bits = modulus.bit_length()
    budget = args.height_bits if args.height_bits is not None else bits - args.margin
    if budget < 1 and (not args.x_out or args.height_bits is not None):
        raise ValueError("provide a positive height budget")
    max_abs = (1 << max(0, budget)) - 1
    raw_limit = max_abs
    if args.x_out:
        x_budget = args.x_bits if args.x_bits is not None else bits - args.margin
        if x_budget < 1 or (1 << x_budget) - 1 > modulus // 2:
            raise ValueError("the X budget must be positive and within the centered lift range")
        x_limit = (1 << x_budget) - 1
        from quotient31 import load_components
        components = load_components()
    elif raw_limit > modulus // 2:
        if not args.symbol or bits <= args.margin:
            raise ValueError("raw height budget exceeds the centered lift range")
        raw_limit = (1 << (bits - args.margin)) - 1
        print(f"Original height budget exceeds M/2. Testing centered raw lifts up to "
              f"{raw_limit.bit_length()} bits; larger originals require more primes.", flush=True)

    projected_limit = max_abs
    projection_bounds = None
    sample_count = args.probe if args.symbol else args.k + args.probe
    if not args.x_out:
        raw_sample = sample_columns(first_rows, pivots, degree, sample_count, random.Random(args.seed))
    probes = []
    symbol_bases = {}
    q_pivots = None
    symbol_multiple = 1
    if args.symbol:
        from symbol_coordinates import quotient_graph, symbol_data
        coeffs, mahler_exponent = symbol_data()
        width = count // (degree + 1)
        t = width - len(coeffs)
        if t < 0:
            raise ValueError("order below common symbol degree")
        # M(Q) <= ||[n^D]Y||_2/M(F), and |Q_j| <= binom(t,j) M(Q).
        norm_bound = math.isqrt(width * max_abs**2)
        if args.x_out:
            component = components["31"]
            x_width = width - len(component) + 1
            if x_width <= 0:
                raise ValueError("order below that of L31")
            # Q'=top(Y)/(|c| F)=±top(X)/G is integral by Gauss's lemma,
            # c=content(top(L31)), G=F/primitive(top(L31)).
            symbol_multiple, x_cofactor, x_exponent = x_symbol_data(coeffs, component)
            coeffs = [v * symbol_multiple for v in coeffs]
            x_norm = math.isqrt(x_width * x_limit**2) + 1
            bounds = [math.comb(t,j) * x_norm >> x_exponent for j in range(t+1)]
            if args.height_bits is not None:
                bounds = [min(h, math.comb(t,j)*(norm_bound+1) // (symbol_multiple << mahler_exponent))
                          for j,h in enumerate(bounds)]
            if args.toeplitz:
                caps = toeplitz_bounds(x_cofactor, t+1, x_exponent, x_width, x_limit)
                bounds = [min(h, cap) for h, cap in zip(bounds, caps)]
                if args.height_bits is not None:
                    caps = toeplitz_bounds(coeffs, t+1, mahler_exponent, width, max_abs)
                    bounds = [min(h, cap) for h, cap in zip(bounds, caps)]
            print(f"right quotient height budget={x_budget} bits; X symbol Mahler exponent={x_exponent}",
                  flush=True)
        else:
            bounds = [(math.comb(t, j) * (norm_bound + 1)) >> mahler_exponent for j in range(t + 1)]
        if args.symbol_bits is not None and args.symbol_bits < 1:
            raise ValueError("symbol bit cap must be positive")

    a = np.zeros((rank, args.k), dtype=object)
    prefix = 1
    for file in files if args.symbol else fit:
        p = file[0]
        rows = first_rows if file == fit[0] else raw_rows(file)
        if args.symbol:
            q_pivots, graph, inverse = quotient_graph(rows, p, degree, coeffs, q_pivots)
            symbol_bases[p] = (graph, inverse)
            if file == fit[0]:
                others = [j for j in range(t + 1) if j not in q_pivots and
                          (args.full_metric or graph[:, j].any())]
                if args.full_metric:
                    # The convolution metric grows a single interior interval
                    # towards the two edges; diagonal bounds only screen hits.
                    others.sort(key=lambda j: (min(j,t-j), j))
                else:
                    others.sort(key=lambda j: (bounds[j], j))
                if len(others) < args.k:
                    raise ValueError(f"only {len(others)} nonzero quotient nonpivots")
                chosen = others[:args.k]
                projection_bounds = [bounds[j] for j in list(q_pivots) + chosen]
                if args.symbol_bits:
                    cap = (1 << args.symbol_bits) - 1
                    projection_bounds = [min(h, cap) for h in projection_bounds]
                projected_limit = max(projection_bounds)
                if projected_limit > modulus // 2:
                    raise ValueError("quotient projection bound exceeds M/2; reduce --symbol-bits")
            small = graph[:, chosen]
        else:
            small = rows[:, raw_sample[:args.k]]
        if file in fit:
            a = crt_step(a, prefix, small, p)
            prefix *= p
            if not args.x_out:
                probes.append((p, rows[:, raw_sample[-args.probe:]].copy()))
    del first_rows, rows
    print(f"fit primes={len(fit)}, holdout primes={[p for p, _ in hold]}, M bits={bits}, "
          f"rank={rank}, LLL dimension={rank+args.k}, projected bound={projected_limit.bit_length()} bits",
          flush=True)
    if projection_bounds is not None:
        entropy = sum(math.log2(2 * h + 1) for h in projection_bounds)
        excess = args.k * math.log2(modulus) - entropy
        print(f"quotient coordinate bounds; log2(index / target box size)={excess:.1f}", flush=True)
    if args.full_metric:
        from convolution_metric import full_metric_pivots
        candidates = full_metric_pivots(center(a, modulus), modulus, x_limit, x_cofactor,
                                        x_exponent, list(q_pivots) + chosen, t, x_width,
                                        delta=args.lll_delta)
    else:
        candidates = reduced_pivots(center(a, modulus), modulus, projected_limit, projection_bounds,
                                    staged=args.staged, delta=args.lll_delta)
    print(f"{len(candidates)} reduced basis rows pass the projected height filter", flush=True)
    quotient_saved = False
    for x in candidates:
        coords = {p: x for p, _ in fit}
        if args.symbol:
            quot = lift(coords, ((p, symbol_bases[p][0]) for p, _ in fit), t + 1)
            if any(abs(int(v)) > bound for v, bound in zip(quot, bounds)):
                continue
            # Check only uniquely centered coordinates against the holdout primes.
            visible = np.array([b <= modulus // 2 for b in bounds])
            visible[list(q_pivots) + chosen] = True
            if any(not np.array_equal(quot[visible] % p, combinations(x, symbol_bases[p][0][:, visible], p))
                   for p, _ in hold):
                continue
            print(f"quotient passes holdouts on {sum(visible)}/{t+1} coordinates", flush=True)
            if args.quotient_out and visible.all() and not quotient_saved:
                with args.quotient_out.open("xb") as dest:
                    np.save(dest, symbol_multiple * quot, allow_pickle=True)
                quotient_saved = True
            if args.x_out:
                if try_integer_quotient(x, symbol_bases, raw_rows, pivots, fit, hold, degree,
                                        x_limit, max_abs if args.height_bits is not None else None,
                                        args, components):
                    return True
                continue
            coords = {p: combinations(x, symbol_bases[p][1], p) for p, _ in fit}
        trial = lift(coords, probes, args.probe)
        scales = denominator_scales(trial, modulus, raw_limit) if args.symbol else [1]
        for scale in scales:
            if max(map(abs, center((scale * trial) % modulus, modulus))) > raw_limit:
                continue
            scaled = {p: [scale * int(v) % p for v in row] for p, row in coords.items()}
            full = lift(scaled, ((file[0], raw_rows(file)) for file in fit), count)
            if max(map(abs, full)) <= raw_limit:
                if save_candidate(full, fit, hold, raw_rows, pivots, degree, args.out):
                    return True
    print("No reduced basis row passed all filters.", flush=True)
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--pattern", default="V_*.npz")
    parser.add_argument("--order", type=int, help="order cap (defaults to the full stored space)")
    parser.add_argument("--head-degree", type=int, help="degree cap on the polynomial at the order cap")
    parser.add_argument("--symbol", action="store_true", help="search in top-symbol quotient coordinates")
    parser.add_argument("--symbol-bits", type=int, help="optional tighter bit cap on projected quotient coordinates")
    parser.add_argument("--quotient-out", type=Path, help="save first fully centered, holdout-matched quotient")
    parser.add_argument("--x-out", type=Path, help="lift and exactly certify X=Y/L31; save primitive X (.npy)")
    parser.add_argument("--x-bits", type=int, help="X coefficient bit cap (default: fit modulus bits minus margin)")
    parser.add_argument("--k", type=int, default=99, help="number of sampled nonpivot columns")
    parser.add_argument("--probe", type=int, default=32, help="number of extra prescreen columns")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--holdout", type=int, default=2)
    parser.add_argument("--height-bits", type=int, help="Y coefficient bit cap (optional second cap with --x-out)")
    parser.add_argument("--margin", type=int, default=64, help="default height budget is modulus bits minus margin")
    parser.add_argument("--staged", action="store_true", help="precondition the main lattice before final exact-basis LLL")
    parser.add_argument("--lll-delta", type=float, default=0.99, help="LLL delta on the main search lattice (default 0.99)")
    parser.add_argument("--toeplitz", action="store_true", help="tighten X symbol coordinate caps by inverting its convolution Gram matrix")
    parser.add_argument("--full-metric", action="store_true", help="use the projected X convolution norm in the search lattice")
    parser.add_argument("--out", type=Path, help="save the first passing candidate to a new .npy")
    args = parser.parse_args()
    raise SystemExit(0 if run(args) else 1)


if __name__ == "__main__":
    main()
