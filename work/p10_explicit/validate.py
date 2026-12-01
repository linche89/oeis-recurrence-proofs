import sys, random, numpy as np, flint
from solve_op import assemble
from core import window_matrix, coeffs_mod
if __name__ == '__main__':
    d = np.load(sys.argv[1]); p, k, Dp = int(d['p']), int(d['k']), int(d['Dp'])
    vec = [int(x) for x in d['vecs'][0]]
    A = assemble(p, k, Dp, vec)                    # (407+k) x (Dp+1), normalized
    np.savez(sys.argv[2], p=p, k=k, Dp=Dp, A=A)
    ctx = flint.fmpz_mod_poly_ctx(p); polys = [ctx([int(x) for x in row]) for row in A]
    print('order', len(polys)-1, 'max degree', max(P.degree() for P in polys), 'deg lead', polys[-1].degree(), 'deg trail', polys[0].degree())
    cm = coeffs_mod(p); r = len(polys)-1; ok = 0
    for _ in range(12):
        n0 = random.randrange(10**6, p - 10**4)
        W = window_matrix(n0, p, L=r+1, cm=cm)
        if W is None: continue
        coeff = np.array([int(P(n0)) for P in polys], dtype=object)
        res = [(int(sum(int(c)*int(w) for c, w in zip(coeff, W[:, j]))) % p) for j in range(W.shape[1])]
        ok += all(x == 0 for x in res)
    print('random-point full checks passed: %d/12' % ok)
    lead = polys[-1]; small = sorted(((int(rr[0]) if int(rr[0]) < p//2 else int(rr[0]) - p), rr[1]) for rr in lead.roots())
    print('roots of leading coeff in F_p:', small)
    tr = polys[0]; print('roots of trailing coeff:', sorted(((int(rr[0]) if int(rr[0]) < p//2 else int(rr[0]) - p), rr[1]) for rr in tr.roots()))
