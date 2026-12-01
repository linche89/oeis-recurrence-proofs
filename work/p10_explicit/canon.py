"""Canonical low-degree operator from a reduced basis of M_K (mod p), plus exact mod-p certification.

The space V_D of operators in M_K with coefficient degree <= D is spanned by the reduced-basis rows of
degree <= D (predictable degree property; for D = min degree, just those rows). We take the RREF of V_D
with coefficients ordered by (shift l descending, power m descending) and output its LAST row: the
canonical element of minimal order (then minimal leading degree), pivot normalized to 1.

usage: python canon.py M_K.npz out.npz [--D D] [--verify]
"""
import sys, argparse, numpy as np, flint
import core


def certify(Y, p, start=1000):
    """Exact mod-p check that operator Y (list of coefficient arrays, ascending in n) annihilates every
    solution of each component recurrence at every n (pseudo-remainder degree bound + full basis test)."""
    order = len(Y) - 1
    D = max(len(np.trim_zeros(np.asarray(c), 'b')) - 1 for c in Y)
    ctx = flint.fmpz_mod_poly_ctx(p)
    polys = [ctx([int(x) for x in c]) for c in Y]
    matrices = core.coeffs_mod(p)
    bounds = [D + (order - s + 1) * (M.shape[1] - 1) for s, M in zip(core.ORDERS, matrices)]
    assert start + max(bounds) + order < p
    pts = list(range(start, start + max(bounds) + 1))
    vals = np.empty((len(pts), order + 1), dtype=np.int64)
    for j, f in enumerate(polys):
        vals[:, j] = [int(v) for v in f.multipoint_evaluate(pts)] if not f.is_zero() else 0
    for (lab, _), M, bound in zip(core.COMPS, matrices, bounds):
        size = M.shape[0] - 1; count = bound + 1
        x = np.arange(start, start + count + order, dtype=np.int64)
        C = core.horner(M, x, p).T.copy()
        sol = np.zeros((count + order, size), dtype=np.int64); sol[:size] = np.eye(size, dtype=np.int64)
        for i in range(count + order - size):
            row = C[i]; assert row[0] and row[-1], ('singular', lab, start + i)
            sol[i + size] = (-pow(int(row[-1]), -1, p) * ((row[:-1] @ sol[i:i + size]) % p)) % p
        for i in range(count):
            r = np.zeros(size, dtype=np.int64)
            for s0 in range(0, order + 1, 256):
                r = (r + vals[i, s0:s0 + 256] @ sol[i + s0:i + min(order + 1, s0 + 256)]) % p
            assert not r.any(), ('nonzero residual', lab, start + i)
        print(f'  certified type {lab}: {count} points', flush=True)
    return True


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('inp'); ap.add_argument('out')
    ap.add_argument('--D', type=int); ap.add_argument('--verify', action='store_true')
    a = ap.parse_args()
    z = np.load(a.inp); p = int(z['p']); B = z['B']; degs = z['degs']
    D = a.D if a.D is not None else int(degs.min())
    rows = []
    for i in range(B.shape[0]):
        for e in range(0, D - int(degs[i]) + 1):
            blk = np.zeros((B.shape[1], D + 1), dtype=np.int64)
            blk[:, e:] = B[i, :, :D + 1 - e]
            rows.append(blk)
    W, Dp1 = B.shape[1], D + 1
    # column order: l descending, m descending
    flat = [r[::-1, ::-1].ravel() for r in rows]
    M = flint.nmod_mat(len(flat), W * Dp1, [int(v) for f in flat for v in f], p)
    Rr, rank = M.rref()
    last = np.array([int(Rr[rank - 1, j]) for j in range(W * Dp1)], dtype=np.int64)
    Y = last.reshape(W, Dp1)[::-1, ::-1]
    nz = [l for l in range(W) if Y[l].any()]
    Y = Y[:nz[-1] + 1]
    print(f'p={p}: dim V_{D} = {rank}; canonical operator order {Y.shape[0]-1}, degree {D}, '
          f'trailing shift {nz[0]}', flush=True)
    if a.verify and p < 2**27:
        certify(list(Y), p)
        print('certified mod p', flush=True)
    # also keep the whole RREF basis of V_D (flat column order: l descending, m descending), for lattice work
    R = np.array([[int(Rr[i, j]) for j in range(W * Dp1)] for i in range(rank)], dtype=np.int64)
    np.savez(a.out, p=p, D=D, Y=Y)
    np.savez_compressed(a.out.replace('Y256_', 'V_'), p=p, D=D, W=W, R=R)


if __name__ == '__main__':
    main()
