"""Find and certify a short integer X such that Y=X L31 is a common left multiple.

    python project_quotient31.py --pattern "V_p*.npz" --k 40 --x-bits 475 --out X.json.gz

The first stage uses only edge shifts of X. Supply original V archives or
quotient31.py project archives. For partial projected input, --basis-pattern
supplies the matching original bases for full lifts of surviving candidates.
"""

import argparse
import math
import random
from pathlib import Path

import numpy as np
from flint import nmod_mat

from project_rref import archives, center, combinations, crt_step, reduced_pivots
from quotient31 import certify, load_components, quotient_image, source_rows


def edge_indices(count, edges):
    return [j for j in range(count) if min(j, count-1-j) < edges]


def edge_rows(file, component, edges, order):
    p, path = file
    with np.load(path, allow_pickle=False) as archive:
        if "X" in archive:
            target_order = int(archive["order"])
            if order is not None and order != target_order:
                raise ValueError(f"{path}: projected input needs the requested order box")
            count = target_order - len(component) + 2
            shifts = edge_indices(count, edges)
            positions = {int(j): i for i, j in enumerate(archive["shifts"])}
            if not all(j in positions for j in shifts):
                raise ValueError(f"{path}: increase the saved edge width or reduce --edges")
            values = archive["X"][:, [positions[j] for j in shifts], :]
        else:
            rows = source_rows(archive, order)
            count = rows.shape[1] - len(component) + 1
            shifts, values = quotient_image(rows, component, p, edges)
    rank, width, powers = values.shape
    if count < 1 or width != len(shifts) or not rank or not powers:
        raise ValueError(f"{path}: invalid edge projection")
    return (count, powers, tuple(map(int, shifts)), rank), values.reshape(rank, -1)


def choose_columns(rows, p, k, probe, seed):
    rank = len(rows)
    columns = np.flatnonzero(np.any(rows != 0, axis=0)).tolist()
    random.Random(seed).shuffle(columns)
    ordered = nmod_mat(rows[:, columns].tolist(), p)
    rr, found = ordered.rref()
    if found != rank:
        raise ValueError(f"only {found}/{rank} directions visible modulo {p}; increase --edges")
    pivot_offsets = [next(j for j in range(len(columns)) if rr[i,j]) for i in range(rank)]
    pivots = [columns[j] for j in pivot_offsets]
    others = [j for j in columns if j not in pivots]
    if len(others) < k + probe:
        raise ValueError("too few active edge columns; increase --edges or reduce --k/--probe")
    return pivots, others[:k+probe]


def full_image(file, weights, component, order, original_paths, shape):
    p, path = file
    count, powers, _, rank = shape
    with np.load(path, allow_pickle=False) as archive:
        if "X" in archive:
            if np.array_equal(archive["shifts"], np.arange(count)):
                values = archive["X"].reshape(rank, count*powers)
                return combinations(weights, values, p)
            if p not in original_paths:
                raise ValueError(f"need original V basis for p={p} via --basis-pattern")
            path = original_paths[p]
    with np.load(path, allow_pickle=False) as archive:
        rows = source_rows(archive, order if order is not None else count+len(component)-2)
    if len(rows) != rank:
        raise ValueError(f"{path}: source rank differs from its quotient projection")
    combined = combinations(weights, rows.reshape(rank, -1), p).reshape(1, *rows.shape[1:])
    _, values = quotient_image(combined, component, p)
    if values.shape != (1, count, powers):
        raise ValueError(f"{path}: unexpected full X shape")
    return values.ravel()


def run(args, components):
    files = archives(args.pattern)
    if not 1 <= args.holdout < len(files):
        raise ValueError("need fit and holdout primes")
    if min(args.edges, args.k, args.probe, args.x_bits) < 1:
        raise ValueError("edges, k, probe and x-bits must be positive")
    if not 0.51**2 < args.lll_delta < 1:
        raise ValueError("LLL delta must be greater than 0.51^2 and less than 1")
    outputs = [path for path in (args.out, args.y_out) if path is not None]
    if (len(outputs) != len(set(outputs)) or any(path.exists() or
            not (path.suffix == ".npy" or path.name.endswith(".json.gz")) for path in outputs)):
        raise ValueError("outputs must be distinct new .npy or .json.gz files")
    fit, hold = files[:-args.holdout], files[-args.holdout:]
    modulus = math.prod(p for p, _ in fit)
    cap = (1 << args.x_bits) - 1
    if cap > modulus//2:
        raise ValueError(f"X budget exceeds centered range at {modulus.bit_length()} modulus bits")
    component = components["31"]
    shape = None
    graph_rows = {}
    prefix = 1
    for file in files:
        p = file[0]
        observed, rows = edge_rows(file, component, args.edges, args.order)
        if shape is None:
            shape = observed
            count, powers, shifts, rank = shape
            pivots, others = choose_columns(rows, p, args.k, args.probe, args.seed)
            sampled = pivots + others
            a = np.zeros((rank, args.k), dtype=object)
        elif shape != observed:
            raise ValueError(f"inconsistent quotient shapes at p={p}")
        info = nmod_mat(rows[:, pivots].tolist(), p)
        if not info.det():
            raise ValueError(f"singular common information set modulo {p}; try another --seed")
        inverse = info.inv()
        graph = inverse * nmod_mat(rows[:, others].tolist(), p)
        small = np.array(graph.tolist(), dtype=np.int64)
        graph_rows[p] = np.array(inverse.tolist(), dtype=np.int64), small
        if file in fit:
            a = crt_step(a, prefix, small[:, :args.k], p)
            prefix *= p

    dim = rank + args.k
    excess = args.k * math.log2(modulus) - dim * math.log2(2*cap+1)
    print(f"fit={len(fit)}, holdout={len(hold)}, M bits={modulus.bit_length()}, rank={rank}, "
          f"dimension={dim}, X budget={args.x_bits} bits, "
          f"log2(index/box) per dimension={excess/dim:.1f}", flush=True)
    candidates = reduced_pivots(center(a, modulus), modulus, cap,
                                staged=args.staged, delta=args.lll_delta)
    print(f"{len(candidates)} LLL rows pass the projection bound", flush=True)
    original_paths = dict(archives(args.basis_pattern)) if args.basis_pattern else {}
    indices = [shifts[j//powers]*powers + j%powers for j in sampled]
    for x in candidates:
        # Screen the selected nonpivots and extra untrained edge probes.
        check = np.zeros(len(others), dtype=object)
        prefix = 1
        for p, _ in fit:
            check = crt_step(check, prefix, combinations(x, graph_rows[p][1], p), p)
            prefix *= p
        check = center(check, modulus)
        if max(map(abs, check)) > cap or any(not np.array_equal(
                check % p, combinations(x, graph_rows[p][1], p)) for p, _ in hold):
            continue
        full = np.zeros(count*powers, dtype=object)
        prefix = 1
        for file in files:
            p = file[0]
            weights = combinations(x, graph_rows[p][0], p)
            image = full_image(file, weights, component, args.order, original_paths, shape)
            expected = [int(v) % p for v in [*x, *check]]
            if not np.array_equal(image[indices], expected):
                raise ValueError(f"edge projection and complete source disagree at p={p}")
            if file in fit:
                full = crt_step(full, prefix, image, p)
                prefix *= p
                if prefix == modulus:
                    full = center(full, modulus)
                    if max(map(abs, full)) > cap:
                        break
            elif not np.array_equal(full % p, image):
                break
        else:
            try:
                certify(full.reshape(count, powers), args.y_out, components, quotient_output=args.out)
            except ValueError as err:
                print(f"candidate failed exact verification: {err}", flush=True)
                continue
            return True
    print("No candidate passed the full search.", flush=True)
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--pattern", default="V_p*.npz", help="snapshot of V or projected X archives")
    parser.add_argument("--basis-pattern", help="original V bases for partial projected inputs")
    parser.add_argument("--order", type=int, help="Y order cap, defaults to the stored box")
    parser.add_argument("--edges", type=int, default=8, help="X shifts used from each end")
    parser.add_argument("--k", type=int, default=40, help="number of nonpivot search coordinates")
    parser.add_argument("--probe", type=int, default=32)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--staged", action="store_true", help="precondition the exact search basis in bit stages")
    parser.add_argument("--lll-delta", type=float, default=0.99, help="LLL reduction parameter (default 0.99)")
    parser.add_argument("--x-bits", type=int, required=True, help="maximum bit length in X")
    parser.add_argument("--holdout", type=int, default=2)
    parser.add_argument("--out", type=Path, help="write certified X")
    parser.add_argument("--y-out", type=Path, help="also write its certified expanded product")
    args = parser.parse_args()
    raise SystemExit(0 if run(args, load_components()) else 1)


if __name__ == "__main__":
    main()
