"""Mod-p test: is the candidate P right-divisible (over F_p(n)) by each component operator?

Fraction-free right reduction  H <- g_s(n+t) H - [S^{t+s}]H * S^t G,  t = ord P - s, ..., 0;
zero final remainder  <=>  G right-divides P over F_p(n)  (all multipliers g_s(n+t) are nonzero polynomials).

usage: python rdiv_test.py P.npz p    (P.npz: 'coefficients' or 'Y' [shift, power])
"""
import sys, glob, numpy as np
from flint import nmod_poly
import core


def polys(arr, p):
    return [nmod_poly([int(x) % p for x in row], p) for row in arr]


def shift(f, t, p):
    return f(nmod_poly([t % p, 1], p)) if f.degree() > 0 else f


def remainder(P, G, p):
    H = list(P); s = len(G) - 1
    while H and H[-1].is_zero(): H.pop()
    for t in range(len(H) - 1 - s, -1, -1):
        top = H[t + s]
        if top.is_zero(): continue
        Gs = [shift(g, t, p) for g in G]
        H = [h * Gs[s] for h in H]
        for j in range(s + 1):
            H[t + j] -= top * Gs[j]
        assert H[t + s].is_zero()
        H = H[:t + s]
    g = nmod_poly([0], p)
    for h in H:
        if not h.is_zero(): g = h if g.is_zero() else g.gcd(h)
    rem = [h for h in H if not h.is_zero()]
    return len(rem) == 0, len(H)


def main():
    path, p = sys.argv[1], int(sys.argv[2])
    z = np.load(path); arr = z['coefficients'] if 'coefficients' in z.files else z['Y']
    P = polys(arr, p)
    print(f'P: order {len(P)-1}, degree {max(f.degree() for f in P)}')
    ops = {lab: polys([[int(c) for c in row] for row in co], p) for lab, co in core.COMPS}
    for f in glob.glob(f'comp/G*_p{p}.npz'):
        ops[f.split('/')[-1].split('\\')[-1][:-4]] = polys(np.load(f)['P'], p)
    for lab, G in ops.items():
        ok, _ = remainder(P, G, p)
        print(f'  right-divisible by {lab:>18s} (order {len(G)-1}): {ok}', flush=True)


if __name__ == '__main__':
    main()
