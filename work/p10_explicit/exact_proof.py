"""Exact proof that an integer operator Y = sum_l Y_l(n) S^l annihilates every solution (on n >= 1) of each
component recurrence L_sigma, hence (by the five-component decomposition) the sequence A264947.

For L_sigma = sum_{j<=s} b_j(n) S^j (s = order, d = coefficient degree, b_s(m) != 0 for all integers m >= 1),
the fixed-step fraction-free right reduction
    H <- b_s(n+t) H - [S^{s+t}]H * S^t L_sigma,      t = r-s, ..., 0       (r = order of Y)
gives Delta_sigma Y = U_sigma L_sigma + E_sigma, Delta_sigma = prod_t b_s(n+t), E_sigma = sum_{j<s} E_{sigma,j}(n) S^j,
deg E_{sigma,j} <= D + (r-s+1) d.  We evaluate this reduction exactly over Z at n0 = 1, ..., bound+1; all zero
implies E_sigma == 0 identically, so for every solution x of L_sigma on n >= 1: Delta_sigma(n) (Yx)(n) = 0 and
Delta_sigma(n) != 0, i.e. (Yx)(n) = 0 for every n >= 1.

usage: python exact_proof.py Y.npy [--procs 30] [--components 4,31,22,211,1111]
"""
import sys, argparse, time, numpy as np, multiprocessing as mp
from flint import fmpz, fmpz_poly
import core

_Y = None; _comps = None


def _init(Ypolys, comps):
    global _Y, _comps
    _Y = [fmpz_poly([int(c) for c in row]) for row in Ypolys]
    _comps = {lab: [fmpz_poly([int(c) for c in poly]) for poly in co] for lab, co in comps}


def residual_at(args):
    lab, n0 = args
    b = _comps[lab]; s = len(b) - 1; r = len(_Y) - 1
    H = [_Y[l](n0) for l in range(r + 1)]
    for t in range(r - s, -1, -1):
        bv = [b[j](n0 + t) for j in range(s + 1)]
        top = H[t + s]; lc = bv[s]
        for l in range(t + s):
            H[l] *= lc
        for j in range(s):
            H[t + j] -= top * bv[j]
        H[t + s] = fmpz(0)
    bad = [j for j in range(s) if H[j] != 0]
    return n0, bad


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('Y'); ap.add_argument('--procs', type=int, default=30)
    ap.add_argument('--components', default='4,31,22,211,1111'); ap.add_argument('--start', type=int, default=1)
    a = ap.parse_args()
    Y = np.load(a.Y, allow_pickle=True)
    r = Y.shape[0] - 1
    D = max(max((i for i, c in enumerate(row) if int(c) != 0), default=-1) for row in Y)
    comps = [(lab, co) for lab, co in core.COMPS if lab in a.components.split(',')]
    print(f'Y: order {r}, degree {D}', flush=True)
    t0 = time.time()
    with mp.Pool(a.procs, initializer=_init, initargs=([list(row) for row in Y], comps)) as pool:
        for lab, co in comps:
            s = len(co) - 1; d = max(len(pp) for pp in co) - 1
            bound = D + (r - s + 1) * d
            pts = range(a.start, a.start + bound + 1)
            nbad = 0; first = None
            for n0, bad in pool.imap_unordered(residual_at, [(lab, n) for n in pts], chunksize=4):
                if bad:
                    nbad += 1; first = first or n0
            print(f'type {lab}: order {s}, deg {d}, bound {bound}, points {len(pts)}, nonzero {nbad}'
                  f'{"" if not nbad else f" (first at n0={first})"}  {time.time()-t0:.0f}s', flush=True)
            if nbad:
                print('FAILED'); sys.exit(1)
    done = sorted(lab for lab, _ in comps)
    if done != sorted(lab for lab, _ in core.COMPS) or a.start != 1:
        print(f'PARTIAL: components {done} verified from n0={a.start}; NOT a full certificate')
        return
    print(f'PROVED: Y (order {r}, degree {D}, primitive integer) annihilates every solution of all five '
          'component recurrences, for all n >= 1')


if __name__ == '__main__':
    main()
