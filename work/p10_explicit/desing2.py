"""Operators of order 406+k, coefficient degree <= Dp annihilating V (mod p), via top-coefficient ansatz.
usage: python desing2.py p k Dp [--g G] [--factor F] [--vec out.npz]"""
import sys, os, time, argparse, subprocess, numpy as np, flint, multiprocessing as mp
from desing import topnorm_kernel, RHO
HERE = os.path.dirname(os.path.abspath(__file__))

def kernels(p, k, pts, procs=30):
    with mp.Pool(procs) as pool:
        res = pool.map(topnorm_kernel, [(n0, p, k) for n0 in pts], chunksize=4)
    bad = [r for r in res if not isinstance(r[1], np.ndarray)]
    assert not bad, bad[:3]
    return np.stack([r[1] for r in res])

def matmod(A, B, p):   # A (a x b), B (b x c) int64 < p < 2^27, chunked to avoid overflow
    out = np.zeros((A.shape[0], B.shape[1]), dtype=np.int64)
    for s in range(0, A.shape[1], 256):
        out = (out + A[:, s:s+256] @ B[s:s+256]) % p
    return out

def build(p, k, Dp, g=16, factor=1.25, base=2000, seed=1, cwin=None):
    U = (k+1)*(Dp+1); c = cwin if cwin else -(-int(factor*U + 60) // (g if g else RHO)); N = Dp + 1 + c
    t = time.time()
    K = kernels(p, k, range(base, base+N))
    xs = (np.arange(base, base+N) % p).astype(np.int64)
    print('kernels N=%d %.1fs' % (N, time.time()-t), flush=True)
    w = np.zeros(Dp+2, dtype=np.int64); w[0] = 1
    for i in range(1, Dp+2): w[i] = (-w[i-1] * (Dp+2-i) * pow(i, -1, p)) % p
    pw = np.ones((N, Dp+1), dtype=np.int64)
    for m in range(1, Dp+1): pw[:, m] = (pw[:, m-1] * xs) % p
    rng = np.random.default_rng(seed)
    if g == 0:
        g = RHO; KG = K          # no compression: every coefficient l is constrained
    else:
        Gm = rng.integers(0, p, size=(g, RHO), dtype=np.int64)
        KG = np.stack([matmod(Gm, K[i], p) for i in range(N)])
    rows = np.zeros((g*c, U), dtype=np.int64)
    for s in range(c):
        Kw = (KG[s:s+Dp+2] * w[:, None, None]) % p               # (Dp+2) x g x (k+1)
        # sum_i Kw[i,a,j] * pw[s+i, m]
        blk = np.einsum('iaj,im->ajm', Kw, pw[s:s+Dp+2]) % p      # Dp+2 <= 511 keeps int64 safe
        rows[s*g:(s+1)*g] = blk.reshape(g, U)
    print('matrix %dx%d %.1fs' % (rows.shape[0], U, time.time()-t), flush=True)
    return rows, U

def nullspace(rows, p, tag, maxnull=4):
    fn = os.path.join(HERE, 'mat_%s.bin' % tag); out = os.path.join(HERE, 'nul_%s.bin' % tag)
    rows.astype(np.uint32).tofile(fn)
    r = subprocess.run([os.path.join(HERE, 'nullsp.exe'), fn, str(rows.shape[0]), str(rows.shape[1]), str(p), out, str(maxnull)],
                       capture_output=True, text=True)
    os.remove(fn)
    rank, nul = [int(x) for x in r.stdout.split()[1::2]]
    vecs = np.fromfile(out, dtype=np.uint32).reshape(-1, rows.shape[1]).astype(np.int64) if nul else None
    os.remove(out)
    return rank, nul, vecs

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('p', type=int); ap.add_argument('k', type=int); ap.add_argument('Dp', type=int)
    ap.add_argument('--g', type=int, default=16); ap.add_argument('--factor', type=float, default=1.25)
    ap.add_argument('--base', type=int, default=2000); ap.add_argument('--vec'); ap.add_argument('--c', type=int)
    a = ap.parse_args(); t = time.time()
    rows, U = build(a.p, a.k, a.Dp, a.g, a.factor, a.base, cwin=a.c)
    rank, nul, vecs = nullspace(rows, a.p, '%d_%d_%d' % (a.p, a.k, a.Dp))
    print('RESULT p=%d k=%d order=%d Dp=%d U=%d rank=%d nullity=%d  %.1fs' % (a.p, a.k, 406+a.k, a.Dp, U, rank, nul, time.time()-t), flush=True)
    if a.vec and nul >= 1: np.savez(a.vec, p=a.p, k=a.k, Dp=a.Dp, vecs=vecs)
