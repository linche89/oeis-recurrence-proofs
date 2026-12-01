"""Derive adjacent order-degree subspaces from an archived modular V basis.

    python probe_shift_box.py --pattern "snap50/V_p*.npz" --order 669 --degree 61
    python probe_shift_box.py --pattern "snap50/V_p*.npz" --order 659 --degree 63
    python probe_shift_box.py --pattern "snap50/V_p*.npz" --order 669 --degree 61 --save-dir derived669

The reported dimension is exact for the subspace constructed at that prime.
The optional V archives are full operator rows, with canon.py's column order.
"""

import argparse
from math import comb
from pathlib import Path

import numpy as np
from flint import nmod_mat

from project_rref import archives, read_basis


def generator_blocks(rows, width, degree, order_cap, degree_cap):
    coeff = rows.reshape(len(rows), width, degree + 1)[:, ::-1, ::-1]
    if order_cap < width:
        for power in range(degree_cap - degree + 1):
            yield 0, power, coeff
        return
    # RREF in decreasing shift order puts independent leading polynomials
    # in the first rows. Their translates remain independent at each new
    # order, as translation n -> n+i is invertible.
    heads = coeff[np.any(coeff[:, -1, :], axis=1)]
    for i in range(order_cap - width + 2):
        yield i, 0, coeff if i == 0 else heads


def coefficient_layer(blocks, order_cap, degree, target, p):
    layer = np.zeros((sum(len(block) for _, _, block in blocks), order_cap + 1), dtype=np.int64)
    offset = 0
    for i, _, block in blocks:
        dest = layer[offset:offset+len(block), i:i+block.shape[1]]
        for k in range(target, degree+1):
            scale = comb(k, target) * pow(i, k-target, p) % p
            if scale:
                # p < 2^31 (enforced in archives); reduce each product before
                # adding the next so intermediate sums fit signed int64.
                dest[:] = (dest + scale * block[:, :, k]) % p
        offset += len(block)
    return layer


def shifted_top(rows, width, degree, p, order_cap, degree_cap):
    """Return combination rows and their [n^degree_cap] shift polynomials (ascending S)."""
    blocks = list(generator_blocks(rows, width, degree, order_cap, degree_cap))
    if order_cap >= width and 0 <= degree_cap < degree:
        high = [coefficient_layer(blocks, order_cap, degree, k, p)
                for k in range(degree_cap+1, degree+1)]
        constraints = nmod_mat(np.concatenate(high, axis=1).tolist(), p)
        level = coefficient_layer(blocks, order_cap, degree, degree_cap, p)
    elif 0 <= order_cap < width-1 and degree_cap > degree:
        # The inputs n^e V are independent by their successive n-degrees if
        # the map reading the top n-degree of V is injective.
        if nmod_mat(blocks[0][2][:,:,degree].tolist(), p).rank() != len(rows):
            raise ValueError("top symbol of source space must be injective for this construction")
        cut = []
        for _, e, block in blocks:
            tail = block[:, order_cap+1:, :]
            padded = np.pad(tail, ((0,0), (0,0), (e,degree_cap-degree-e)))
            cut.append(padded.reshape(len(rows), -1))
        constraints = nmod_mat(np.concatenate(cut).tolist(), p)
        level = np.zeros((constraints.nrows(), order_cap+1), dtype=np.int64)
        level[-len(rows):] = blocks[-1][2][:, :order_cap+1, degree]
    else:
        raise ValueError("increase order and decrease degree, or decrease order and increase degree")
    ns, nullity = constraints.transpose().nullspace()
    kernel = nmod_mat(nullity, constraints.nrows(),
                      [ns[i, j] for j in range(nullity) for i in range(constraints.nrows())], p)
    return kernel, kernel * nmod_mat(level.tolist(), p)


def expand_basis(rows, width, degree, p, order_cap, degree_cap, kernel, top):
    """Apply each constant combination before the Ore shift, batching complete polynomials."""
    count = kernel.nrows()
    if not count:
        raise ValueError("no nonzero rows to export")
    result = np.zeros((count, max(width, order_cap+1), max(degree,degree_cap)+1), dtype=np.int64)
    start = 0
    for shift, e, block in generator_blocks(rows, width, degree, order_cap, degree_cap):
        coeff = nmod_mat([[kernel[i, j] for j in range(start, start+len(block))]
                          for i in range(count)], p)
        start += len(block)
        trans = nmod_mat([[comb(k, j)*pow(shift, k-j, p) % p if j <= k else 0
                           for j in range(degree+1)] for k in range(degree+1)], p)
        # Bound transient Python/FLINT storage by grouping source shifts.
        for left in range(0, width, 64):
            stop = min(left+64, width)
            source = block[:, left:stop, :].reshape(len(block), -1)
            part = coeff * nmod_mat(source.tolist(), p)
            vals = np.array(part.tolist(), dtype=np.int64).reshape(-1, degree+1)
            if shift:
                vals = np.array((nmod_mat(vals.tolist(), p) * trans).tolist(), dtype=np.int64)
            dest = result[:, shift+left:shift+stop, e:e+degree+1]
            dest[:] = (dest + vals.reshape(dest.shape)) % p
    if np.any(result[:, order_cap+1:]) or np.any(result[:, :, degree_cap+1:]) or not np.array_equal(
            result[:, :order_cap+1, degree_cap], np.array(top.tolist(), dtype=np.int64)):
        raise ArithmeticError("full expansion disagrees with the independently computed top layers")
    flat = result[:, order_cap::-1, degree_cap::-1].reshape(count, -1)
    reduced, rank = nmod_mat(flat.tolist(), p).rref()
    if rank != count:
        raise ArithmeticError("full rows lost rank")
    return np.array(reduced.tolist(), dtype=np.int64)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pattern", default="V_p*.npz")
    parser.add_argument("--order", required=True, type=int)
    parser.add_argument("--degree", required=True, type=int)
    parser.add_argument("--save-dir", type=Path, help="write full RREF archives for an ordinary search")
    args = parser.parse_args()
    files = archives(args.pattern)
    if not files:
        parser.error("no matching source bases")
    profile = None
    for file in files:
        p = file[0]
        profile, _, rows = read_basis(file, None, profile)
        width, degree, _ = profile
        kernel, top = shifted_top(rows, width, degree, p, args.order, args.degree)
        print(f"p={p} order={args.order} degree={args.degree} generators={kernel.ncols()} "
              f"subspace_dimension={kernel.nrows()} symbol_rank={top.rank()}", flush=True)
        if args.save_dir is not None:
            output = args.save_dir / f"V_p{p}.npz"
            if output.exists():
                raise FileExistsError(output)
            basis = expand_basis(rows, width, degree, p, args.order, args.degree, kernel, top)
            args.save_dir.mkdir(parents=True, exist_ok=True)
            with output.open("xb") as stream:
                np.savez_compressed(stream, p=p, W=args.order+1, D=args.degree, R=basis)


if __name__ == "__main__":
    main()
