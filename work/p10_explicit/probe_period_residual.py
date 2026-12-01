"""Measure and interpolate the 22/211 compact subsystem and its images.

Run from any directory, e.g. python probe_period_residual.py --prime 998244353
--samples 3072 --fit lambda 52 --outdir output. Every reconstructed row is
checked on all columns and every remaining observation point.
"""
import argparse
import json
from pathlib import Path
import sys

import numpy as np
from flint import fmpz_mod_poly_ctx, nmod_mat

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solutions" / "P10_A264947" / "code" / "independent"))
from probe_period_gcrd import (DATA, compact_window, euler_pair, fundamental,
                               integer_prolongation, mod_dot, normalized_rows,
                               standard_values)
from verify_fifth_prolongation import fifth_euler_rows, mellin
from ratrec import Tree, ratrec_bm
from check_actual_right_factor import checked_quotient, read_operator


def read_candidate(prime, order):
    standard = HERE / f"actual_candidate_r{order}_p{prime}.npz"
    batch = HERE / "img52" / f"c52_p{prime}.npz"
    path = batch if str(order) == "52" and not standard.exists() else standard
    with np.load(path,allow_pickle=False) as archive:
        prime_key, table_key = ("prime","coefficients") if "prime" in archive else ("p","Y")
        table = archive[table_key]
        if int(archive[prime_key]) != prime or table.shape[0] != int(order)+1:
            raise ValueError(f"wrong prime or order in {path}")
        return table.astype(np.int64, copy=False)


def certify_image(prime, order, directory):
    """Verify an exact cleared Ore product U P = V Lambda over F_p(n)."""
    from flint import nmod_poly
    def load(path):
        p, op = read_operator(path)
        if p != prime:
            raise ValueError(f"wrong prime in {path}")
        return op
    lam = load(directory / f"lambda22_211_p{prime}.npz")
    candidate = [nmod_poly(row.tolist(),prime) for row in read_candidate(prime,order)]
    residual = load(directory / f"residual22_211_P{order}_p{prime}.npz")
    n = nmod_poly([0,1],prime)
    product = [nmod_poly([],prime) for _ in range(len(residual)+len(candidate)-1)]
    for k,u in enumerate(residual):
        for j, a in enumerate(candidate):
            product[j+k] += u * a(n+k)
    quotient = checked_quotient(product, lam, prime)
    content = product[-1]
    for row in product:
        content = content.gcd(row)
    print(f"full Ore identity p={prime} P{order}: residual_order={len(residual)-1} "
          f"residual_degree={max(u.degree() for u in residual)} "
          f"primitive_quotient_order={len(quotient)-1} "
          f"primitive_quotient_degree={max(v.degree() for v in quotient)} "
          f"raw_product_degree={max(v.degree() for v in product)} content_degree={content.degree()}",flush=True)


def certify_system(prime, directory):
    """Check Lambda on the original 22 operator and on the common 211 factor."""
    from flint import nmod_poly
    p, lam = read_operator(directory / f"lambda22_211_p{prime}.npz")
    q, g = read_operator(directory / f"compact211_p{prime}.npz")
    if p != prime or q != prime:
        raise ValueError("system archive prime mismatch")
    original = json.loads((DATA / "global10" / "recurrence_spec.json").read_text())
    polynomial = lambda row: nmod_poly([int(c)%p for c in row],p)
    ops = {row["label"]:[polynomial(c) for c in row["coefficients"]]
           for row in original["components"] if row["label"] in ("22","211")}
    first, _ = integer_prolongation("211")
    extra = [("first",first), ("fifth",mellin(fifth_euler_rows()))]
    checks = [("Lambda / L22",lam,ops["22"]), ("Lambda / G211",lam,g),
              ("old211 / G211",ops["211"],g)]
    checks.extend((f"{name}211 / G211",[polynomial(c) for c in op],g) for name,op in extra)
    for name, lhs, rhs in checks:
        quotient = checked_quotient(lhs,rhs,p)
        print(f"full Ore identity p={prime} {name} quotient_order={len(quotient)-1} "
              f"primitive_quotient_degree={max(q.degree() for q in quotient)}",flush=True)


def compact_pair(p, start, length):
    original = json.loads((DATA / "global10" / "recurrence_spec.json").read_text())
    op22 = next(row["coefficients"] for row in original["components"] if row["label"] == "22")
    space22 = fundamental(standard_values(op22, start, length-len(op22)+1, p), p)
    a, _ = euler_pair("211", p)
    first, _ = integer_prolongation("211")
    fifth = mellin(fifth_euler_rows())
    constraints = [[list(map(int, v)) for v in op] for op in (first, fifth)]
    space211 = compact_window(a, constraints, start, length, p, 20)
    return np.column_stack((space22, space211))


def image(p, start, states, operator):
    count = len(states) - len(operator) + 1
    xs = list(range(start, start + count))
    ctx = fmpz_mod_poly_ctx(p)
    values = np.array([list(map(int, ctx(row.tolist()).multipoint_evaluate(xs)))
                       for row in operator], dtype=np.int64).T
    return np.stack([mod_dot(row,states[i:i+len(row)],p) for i,row in enumerate(values)])


def ranks(p, states):
    def rank(rows):
        return nmod_mat(rows[:80].tolist(), p).rank()
    r22 = rank(states[:, :12])
    r211 = rank(states[:, 12:])
    combined = rank(states)
    return r22, r211, r22+r211-combined, combined


def interpolate(xs, rows, p):
    """Reconstruct the primitive polynomial vector with monic final coordinate."""
    holdout = min(160, max(32, len(xs)//16))
    k = len(xs)-holdout
    ctx = fmpz_mod_poly_ctx(p)
    xs = xs.tolist()
    tree = Tree(xs[:k], ctx)
    rng = np.random.default_rng(264947)
    weights = rng.integers(0, p, size=rows.shape[1], dtype=np.int64)
    projected = mod_dot(rows[:k], weights, p)
    numerator, denominator = ratrec_bm(tree, tree.interpolate(projected), k)
    if numerator is None or denominator is None:
        raise ArithmeticError(f"denominator unresolved on {k} samples")
    denominator /= denominator.leading_coefficient()
    denfit = np.array(list(map(int, denominator.multipoint_evaluate(xs[:k]))), dtype=np.int64)
    denhold = np.array(list(map(int, denominator.multipoint_evaluate(xs[k:]))), dtype=np.int64)
    polynomials = []
    for j in range(rows.shape[1]):
        poly = tree.interpolate(denfit*rows[:k, j] % p)
        if poly.degree() >= k - 20:
            raise ArithmeticError(f"coordinate {j} failed the reconstruction degree bound")
        observed = np.array(list(map(int, poly.multipoint_evaluate(xs[k:]))), dtype=np.int64)
        if np.any(observed != denhold*rows[k:,j] % p):
            raise ArithmeticError(f"coordinate {j} failed held-out points")
        polynomials.append(poly)
    common = polynomials[-1]
    for poly in polynomials:
        common = common.gcd(poly)
    if common.degree() != 0:
        raise ArithmeticError("nonprimitive reconstructed vector")
    width = max(map(len, polynomials))
    table = np.zeros((len(polynomials),width),dtype=np.int64)
    for j, poly in enumerate(polynomials):
        table[j,:len(poly)] = list(map(int, poly))
    return table, k, holdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", required=True, type=int)
    parser.add_argument("--start", default=1000, type=int)
    parser.add_argument("--samples", default=80, type=int)
    parser.add_argument("--fit", choices=["lambda", "211", "41", "52"], nargs="*", default=[])
    parser.add_argument("--outdir", type=Path)
    parser.add_argument("--verify", choices=["41","52"], nargs="+",
                        help="check existing residual/Lambda archives by full Ore multiplication")
    parser.add_argument("--verify-system", action="store_true",
                        help="check the component and Lambda right-factor relationships by full Ore products")
    args = parser.parse_args()
    p = args.prime
    if bool(args.fit or args.verify or args.verify_system) != bool(args.outdir) or args.samples < 80:
        parser.error("supply --outdir with --fit or --verify, and at least 80 samples")
    if (args.verify or args.verify_system) and not args.fit:
        for key in args.verify or []:
            certify_image(p, key, args.outdir)
        if args.verify_system:
            certify_system(p, args.outdir)
        return
    pair = compact_pair(p, args.start, args.samples+84)
    for key in (args.fit or ("lambda","41","52")):
        if key == "lambda":
            states = pair
        elif key == "211":
            states = pair[:,12:]
        else:
            states = image(p, args.start, pair, read_candidate(p,key))
        if key == "211":
            rank = nmod_mat(states[:80].tolist(),p).rank()
        else:
            r22,r211,overlap,rank = ranks(p, states)
            print(f"{key} p={p} rank22={r22} rank211={r211} intersection={overlap} total={rank}",flush=True)
        if key in args.fit:
            xs, rows = normalized_rows(states, p, args.start, args.samples, rank)
            table, fit, holdout = interpolate(xs, rows, p)
            name = {"211":"compact211","lambda":"lambda22_211"}.get(key,f"residual22_211_P{key}")
            args.outdir.mkdir(exist_ok=True, parents=True)
            path = args.outdir / f"{name}_p{p}.npz"
            if path.exists():
                with np.load(path,allow_pickle=False) as old:
                    if int(old["p"]) != p or not np.array_equal(old["P"],table):
                        raise ArithmeticError(f"previous archive differs at {path}")
            else:
                with path.open("xb") as stream:
                    np.savez_compressed(stream,p=p,P=table)
            print(f"{name}: order={table.shape[0]-1} degree={table.shape[1]-1}, "
                  f"fit={fit} holdout={holdout} singular={args.samples-len(xs)} path={path}",flush=True)
    for key in args.verify or []:
        certify_image(p, key, args.outdir)
    if args.verify_system:
        certify_system(p, args.outdir)


if __name__=="__main__":
    main()
