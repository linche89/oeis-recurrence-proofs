import sys, numpy as np, flint, multiprocessing as mp, pickle, time
from core import window_matrix, coeffs_mod, R
ORD = 406
_cm = {}
def kernel_at(args):
    n0, p = args
    if p not in _cm: _cm[p] = coeffs_mod(p)
    W = window_matrix(n0, p, L=ORD+1, cm=_cm[p])
    if W is None: return n0, None
    M = flint.nmod_mat(W.shape[1], W.shape[0], [int(x) for x in W.T.ravel()], p)  # 416 x 407
    X, nul = M.nullspace()
    if nul != 1: return n0, ('nul', nul)
    v = [int(X[i, 0]) for i in range(ORD+1)]
    if v[ORD] == 0: return n0, ('lastzero',)
    inv = pow(v[ORD], -1, p)
    return n0, [x*inv % p for x in v]

def run(p, points, procs=30):  # noqa
    with mp.Pool(procs) as pool:
        res = pool.map(kernel_at, [(n0, p) for n0 in points], chunksize=8)
    return res

if __name__ == '__main__':
    p = int(sys.argv[1]); start = int(sys.argv[2]); K = int(sys.argv[3]); out = sys.argv[4]
    t = time.time()
    res = run(p, range(start, start+K))
    bad = [r for r in res if not isinstance(r[1], list)]
    print('p', p, 'points', K, 'bad', len(bad), bad[:5], 'time %.1f' % (time.time()-t))
    pickle.dump({'p': p, 'res': [r for r in res if isinstance(r[1], list)]}, open(out, 'wb'))
