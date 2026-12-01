"""Desingularize the order-406 LCLM mod p with Sage's shifted Popov form.

usage (inside WSL, conda env 'sage'):
    sage -python popov_sage.py <op406_p.npz> <k> [--out Y.npz] [--time-only]

Lattice (verified by verify_adjacent.py): b_0 = e_0, b_i = (e_i - c(n+i-1) e_{i-1}) / G(n+i-1),
where G = gcd(a_0(n), a_406(n+1)) and c = a_405(n+1) a_406(n)^{-1} mod G.
Column-cleared matrix A has row i = numerators of b_i over den_j = edges[j] edges[j+1],
edges = [1, G(n), ..., G(n+k-1), 1].  deg(Q L) = 7684 + max_j (deg N_j - deg den_j),
so the shifted row degree with shifts s_j = 7684 - deg den_j is the product degree.
"""
import sys, time, argparse
import numpy as np
from sage.all import GF, PolynomialRing, matrix, vector

ap = argparse.ArgumentParser()
ap.add_argument('op'); ap.add_argument('k', type=int)
ap.add_argument('--out'); ap.add_argument('--time-only', action='store_true')
a = ap.parse_args()

t0 = time.time()
arc = np.load(a.op); p = int(arc['p']); P = arc['P']
F = GF(p); R = PolynomialRing(F, 'n'); n = R.gen()
L = [R([int(x) for x in row]) for row in P]
order = len(L) - 1; d = max(f.degree() for f in L)
sh = lambda f, i=1: f(n + i)
G = L[0].gcd(sh(L[-1]))
assert G.degree() == 7651, G.degree()
g_, inv, _ = L[-1].xgcd(G); assert g_ == 1
c = (sh(L[-2]) * inv) % G
for j in range(order + 2):          # verify S L - c L == 0 mod G
    aj = L[j] if j <= order else R(0)
    bj = sh(L[j - 1]) if j > 0 else R(0)
    assert (bj - c * aj) % G == 0, j
print(f'p={p} order={order} deg={d} degG={G.degree()} adjacency verified  {time.time()-t0:.1f}s', flush=True)

k = a.k; m = k + 1
edges = [R(1)] + [sh(G, i) for i in range(k)] + [R(1)]
den = [edges[j] * edges[j + 1] for j in range(m)]
A = matrix(R, m, m, sparse=False)
A[0, 0] = den[0]
for i in range(1, m):
    A[i, i - 1] = -sh(c, i - 1) * edges[i - 1]
    A[i, i] = edges[i + 1]
shifts = [d - den[j].degree() for j in range(m)]
t1 = time.time()
B = A.popov_form(shifts=shifts)
t2 = time.time()
degs = [int(x) for x in B.row_degrees(shifts=shifts)]
print(f'k={k}: popov {t2-t1:.1f}s  sum row degrees={sum(degs)} (expected {m*d - k*G.degree()})  min={min(degs)}  max={max(degs)}', flush=True)
if a.time_only:
    sys.exit(0)

# canonical choice: minimal shifted degree, then smallest pivot index (rows of Popov form are sorted by pivot)
best = min(range(m), key=lambda i: (degs[i], i))
D = degs[best]
N = [B[best, j] for j in range(m)]
# Y_l(x) = sum_j N_j(x)/den_j(x) * L_{l-j}(x+j), l = 0..order+k ; deg Y_l <= D
npts = D + 1 + 8
xs = []; x = 10**6
while len(xs) < npts:
    if all(den[j](x) != 0 for j in range(m)): xs.append(F(x))
    x += 1
qv = [[N[j](xx) / den[j](xx) for j in range(m)] for xx in xs]
Lv = [[[L[l](xx + j) for l in range(order + 1)] for j in range(m)] for xx in xs]
Y = []
for l in range(order + m):
    vals = []
    for t, xx in enumerate(xs):
        s = F(0)
        for j in range(max(0, l - order), min(m - 1, l) + 1):
            s += qv[t][j] * Lv[t][j][l - j]
        vals.append(s)
    f = R.lagrange_polynomial(list(zip(xs[:D + 1], vals[:D + 1])))
    assert all(f(xs[i]) == vals[i] for i in range(D + 1, npts)), ('degree check failed', l)
    Y.append(f)
lead = Y[-1]
while lead == 0:
    Y.pop(); lead = Y[-1]
ref = lead.leading_coefficient()
Y = [f / ref for f in Y]
arr = np.zeros((len(Y), D + 1), dtype=np.int64)
for l, f in enumerate(Y):
    cs = [int(z) for z in f.list()]
    arr[l, :len(cs)] = cs
print(f'Y: order={len(Y)-1} maxdeg={max(f.degree() for f in Y if f != 0)} row={best} pivotdeg={D}  {time.time()-t0:.1f}s', flush=True)
if a.out:
    np.savez(a.out, p=p, k=k, row=best, degs=np.array(degs), P=arr)
