import numpy as np
from desing2 import build
from desing import RHO
if __name__ == '__main__':
    d = np.load('op588_p1_vec.npz'); p, k, Dp = int(d['p']), int(d['k']), int(d['Dp'])
    v = d['vecs'][0].astype(np.int64)
    rows, U = build(p, k, Dp, g=16, factor=1.25, base=2000, seed=1)
    r = np.zeros(rows.shape[0], dtype=np.int64)
    for s in range(0, U, 256): r = (r + rows[:, s:s+256] @ v[s:s+256]) % p
    print('compressed system residual nonzero rows:', int((r != 0).sum()), 'of', rows.shape[0])
    rows2, _ = build(p, k, Dp, g=0, factor=1.25, base=2000, seed=1, cwin=8)
    r2 = np.zeros(rows2.shape[0], dtype=np.int64)
    for s in range(0, U, 256): r2 = (r2 + rows2[:, s:s+256] @ v[s:s+256]) % p
    print('full per-l system (8 windows) residual nonzero rows:', int((r2 != 0).sum()), 'of', rows2.shape[0])
