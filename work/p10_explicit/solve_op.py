"""usage: python solve_op.py p k Dp [out.npz]  -> nullity; if out given and nullity==1, save normalized operator mod p"""
import sys, time, numpy as np, flint
from desing import build_and_solve, topnorm_kernel, RHO
import multiprocessing as mp

def solve(p, k, Dp, base=2000, want_vec=False):
    rows, U, t = build_and_solve(p, k, Dp, base)
    M = flint.nmod_mat(rows.shape[0], U, rows.ravel().tolist(), p); del rows
    if not want_vec:
        rk = M.rank(); return U - rk, None
    X, nul = M.nullspace()
    if nul != 1: return nul, None
    vec = [int(X[i, 0]) for i in range(U)]
    return 1, vec

def assemble(p, k, Dp, vec, base=2000):
    """top coefficients from vec; lower coefficients by interpolation of T_j*K over fresh points."""
    ctx = flint.fmpz_mod_poly_ctx(p)
    T = [ctx(vec[j*(Dp+1):(j+1)*(Dp+1)]) for j in range(k+1)]
    pts = list(range(base + 50000, base + 50000 + Dp + 1 + 8))
    with mp.Pool(30) as pool:
        res = pool.map(topnorm_kernel, [(n0, p, k) for n0 in pts])
    from ratrec import Tree
    tr = Tree(pts[:Dp+1], ctx)
    lows = []
    vals = np.zeros((len(pts), RHO), dtype=object)
    for i, (n0, Kmat) in enumerate(res):
        tv = [int(Tj(n0)) for Tj in T]
        for l in range(RHO):
            vals[i, l] = sum(int(Kmat[l, j]) * tv[j] for j in range(k+1)) % p
    for l in range(RHO):
        P = tr.interpolate([int(v) for v in vals[:Dp+1, l]])
        assert all(P(pts[i]) == int(vals[i, l]) for i in range(Dp+1, len(pts))), ('not degree <= Dp', l)
        lows.append(P)
    ops = lows + T
    A = np.zeros((RHO+k+1, Dp+1), dtype=np.int64)
    for l, P in enumerate(ops):
        c = [int(z) for z in P.coeffs()]; A[l, :len(c)] = c
    lc = int(A[-1, Dp]); assert lc != 0, 'normalization coefficient vanishes'
    A = (A * pow(lc, -1, p)) % p
    return A

if __name__ == '__main__':
    p, k, Dp = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    out = sys.argv[4] if len(sys.argv) > 4 else None
    t = time.time()
    nul, vec = solve(p, k, Dp, want_vec=bool(out))
    print('p=%d k=%d order=%d Dp=%d nullity=%d  %.1fs' % (p, k, RHO+k, Dp, nul, time.time()-t), flush=True)
    if out and nul == 1:
        A = assemble(p, k, Dp, vec)
        np.savez(out, p=p, k=k, Dp=Dp, A=A)
        print('saved', out, A.shape, '%.1fs' % (time.time()-t))
