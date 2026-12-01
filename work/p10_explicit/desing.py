"""Find an operator of order 406+k, coefficient degree <= Dp, annihilating the component sum space V (mod p).
usage: python desing.py p k Dp [base] [extra_c]"""
import sys, time, numpy as np, flint, multiprocessing as mp
from core import window_matrix, coeffs_mod
RHO = 406
_cm = {}
def topnorm_kernel(args):
    n0, p, k = args
    if p not in _cm: _cm[p] = coeffs_mod(p)
    r = RHO + k
    W = window_matrix(n0, p, L=r+1, cm=_cm[p])
    if W is None: return n0, None
    M = flint.nmod_mat(W.shape[1], W.shape[0], [int(x) for x in W.T.ravel()], p)
    X, nul = M.nullspace()
    if nul != k+1: return n0, ('nul', nul)
    Xs = flint.nmod_mat(r+1, k+1, [int(X[i, j]) for i in range(r+1) for j in range(k+1)], p)
    top = flint.nmod_mat(k+1, k+1, [int(Xs[RHO+i, j]) for i in range(k+1) for j in range(k+1)], p)
    try: Xn = Xs * top.inv()
    except Exception: return n0, ('topsingular',)
    return n0, np.array([[int(Xn[l, j]) for j in range(k+1)] for l in range(RHO)], dtype=np.int64)

def build_and_solve(p, k, Dp, base=2000, extra=40, procs=30, factor=1.0):
    U = (k+1)*(Dp+1)
    import os; factor = float(os.environ.get("CFACTOR", factor))
    c = -(-(int(factor*U) + extra) // RHO)
    N = Dp + 1 + c
    t = time.time()
    with mp.Pool(procs) as pool:
        res = pool.map(topnorm_kernel, [(base+i, p, k) for i in range(N)], chunksize=4)
    bad = [r for r in res if not isinstance(r[1], np.ndarray)]
    assert not bad, bad[:3]
    K = np.stack([r[1] for r in res])            # N x 406 x (k+1)
    xs = np.array([r[0] for r in res], dtype=np.int64) % p
    print('kernels: N=%d  %.1fs' % (N, time.time()-t), flush=True)
    # binomial weights for (Dp+1)-th finite difference
    w = np.zeros(Dp+2, dtype=np.int64); w[0] = 1
    for i in range(1, Dp+2): w[i] = (-w[i-1] * (Dp+2-i) * pow(i, -1, p)) % p
    pw = np.ones((N, Dp+1), dtype=np.int64)
    for m in range(1, Dp+1): pw[:, m] = (pw[:, m-1] * xs) % p
    # row (l,s), col (j,m): sum_i w_i * xs[s+i]^m * K[s+i, l, j]
    rows = np.zeros((RHO*c, U), dtype=np.int64)
    for s in range(c):
        Kw = (K[s:s+Dp+2] * w[:, None, None]) % p           # (Dp+2) x 406 x (k+1)
        blk = np.einsum('ilj,im->ljm', Kw, pw[s:s+Dp+2]) % p    # may overflow? check bounds
        rows[s*RHO:(s+1)*RHO] = blk.reshape(RHO, U)
    print('matrix %dx%d built %.1fs' % (rows.shape[0], U, time.time()-t), flush=True)
    return rows, U, t

if __name__ == '__main__':
    p = int(sys.argv[1]); k = int(sys.argv[2]); Dp = int(sys.argv[3])
    base = int(sys.argv[4]) if len(sys.argv) > 4 else 2000
    rows, U, t = build_and_solve(p, k, Dp, base)
    np.save('desing_rows_p%d_k%d_D%d.npy' % (p, k, Dp), rows)
    M = flint.nmod_mat(rows.shape[0], U, rows.ravel().tolist(), p)
    print('nmod_mat created %.1fs' % (time.time()-t), flush=True)
    rk = M.rank()
    print('k=%d Dp=%d unknowns=%d rank=%d nullity=%d  %.1fs' % (k, Dp, U, rk, U-rk, time.time()-t), flush=True)
