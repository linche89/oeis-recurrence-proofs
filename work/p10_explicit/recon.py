"""Reconstruct the primitive order-406 operator mod p from sampled normalized kernels.
usage: python recon.py samples.npz K out.npz"""
import sys, time, random, numpy as np, flint
from ratrec import Tree, ratrec_bm
d = np.load(sys.argv[1]); p = int(d['p']); xs = [int(x) for x in d['xs']]; V = d['vals']
K = int(sys.argv[2]); ctx = flint.fmpz_mod_poly_ctx(p)
t = time.time()
T = Tree(xs[:K], ctx)
rnd = np.array([random.randrange(p) for _ in range(V.shape[1])], dtype=object)
comb = [int(sum(int(a)*int(b) for a, b in zip(V[i], rnd)) % p) for i in range(K)]
F = T.interpolate(comb)
N, D = ratrec_bm(T, F, K)
if D is None: print('denominator undetermined at K =', K); sys.exit(1)
print('deg P406 =', D.degree(), 'deg numerator', N.degree(), '%.1fs' % (time.time()-t), flush=True)
# holdout check of the combination
H = range(K, min(K+200, len(xs)))
print('holdout combo ok:', all(N(xs[i]) == D(xs[i]) * comb_i for i, comb_i in [(i, int(sum(int(a)*int(b) for a, b in zip(V[i], rnd)) % p)) for i in H]))
# P_l = D * kappa_l
Dv = [int(z) for z in D.multipoint_evaluate(xs[:K])]
dmax = 0; coeffs = []
deg_need = D.degree()
for l in range(V.shape[1]):
    vals = [(Dv[i] * int(V[i, l])) % p for i in range(K)]
    P = T.interpolate(vals)
    if P.degree() > K - 50: print('ell', l, 'not polynomial in range'); sys.exit(1)
    dmax = max(dmax, P.degree()); coeffs.append(P.coeffs())
print('max deg P_l =', dmax, 'time %.1fs' % (time.time()-t), flush=True)
# holdout check of all coefficients at a few points
Ps = [ctx(c) for c in coeffs]
bad = 0
for i in list(H)[:20]:
    Dx = D(xs[i])
    for l in range(V.shape[1]):
        if Ps[l](xs[i]) != Dx * int(V[i, l]): bad += 1
print('holdout full check bad =', bad)
L = dmax + 1
arr = np.zeros((V.shape[1], L), dtype=np.int64)
for l, c in enumerate(coeffs): arr[l, :len(c)] = [int(z) for z in c]
np.savez(sys.argv[3], p=p, P=arr)
# singularity scan: integer roots of P406 in [-5000, 5000]
roots = [int(r[0]) for r in D.roots()]
small = sorted(((r if r < p//2 else r - p), m) for r, m in [(int(rr[0]), rr[1]) for rr in D.roots()] if (r < 10**6 or p - r < 10**6))
print('roots of P406 in F_p:', len(roots), 'small integer roots (value, mult):', small)
