import pickle, sys, time
from ratrec import ratrec
d = pickle.load(open(sys.argv[1], 'rb')); p = d['p']; res = d['res']
for ell in [0, 200, 405]:
    for K in [1000, 2000, 3000, len(res)]:
        xs = [r[0] for r in res[:K]]; ys = [r[1][ell] for r in res[:K]]
        t = time.time(); N, D = ratrec(xs, ys, p)
        # validate on held-out points
        ok = all((N(x) - D(x)*y) == 0 for x, y in zip([r[0] for r in res[K:K+50]], [r[1][ell] for r in res[K:K+50]])) if K < len(res) else None
        print('ell', ell, 'K', K, 'degN', N.degree(), 'degD', D.degree(), 'holdout ok', ok, '%.1fs' % (time.time()-t), flush=True)
