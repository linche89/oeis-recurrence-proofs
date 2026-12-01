import numpy as np, flint, multiprocessing as mp
from desing import topnorm_kernel, RHO
from ratrec import Tree
if __name__ == '__main__':
    d = np.load('op588_p1_vec.npz'); p, k, Dp = int(d['p']), int(d['k']), int(d['Dp'])
    vec = [int(x) for x in d['vecs'][0]]; ctx = flint.fmpz_mod_poly_ctx(p)
    T = [ctx(vec[j*(Dp+1):(j+1)*(Dp+1)]) for j in range(k+1)]
    print('top degrees', [t.degree() for t in T[-3:]], 'zero tops', sum(t.is_zero() for t in T))
    for base in [2000, 2500, 3200, 10000, 52000]:
        pts = list(range(base, base+Dp+1+6))
        with mp.Pool(30) as pool: res = pool.map(topnorm_kernel, [(n0, p, k) for n0 in pts])
        tr = Tree(pts[:Dp+1], ctx); fails = 0
        for l in [0, 1, 100, 300, 405]:
            vals = [sum(int(K[l, j]) * int(T[j](n0)) for j in range(k+1)) % p for n0, K in res]
            P = tr.interpolate(vals[:Dp+1]); fails += sum(P(pts[i]) != vals[i] for i in range(Dp+1, len(pts)))
        print('base', base, 'fails', fails, flush=True)
