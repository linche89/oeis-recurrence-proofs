import sys, time, random, numpy as np, flint
from core import *
for p in [134217689, 134217649]:
    cm = coeffs_mod(p)
    for n0 in [random.randrange(10**3, p-1000) for _ in range(2)] + [1, 7, 50]:
        t = time.time(); W = window_matrix(n0, p, cm=cm)
        if W is None: print('singular', n0); continue
        t1 = time.time(); M = to_nmod(W, p); rk = M.rank()
        print(p, n0, 'rank', rk, 'build %.2fs rank %.2fs' % (t1-t, time.time()-t1), flush=True)
