"""Mod-p right gcds between the candidate and component operators (orders only)."""
import sys, glob, numpy as np
from flint import nmod_poly
import core
from rdiv_test import polys, shift

def rrem(A, B, p):
    H = list(A); s = len(B) - 1
    for t in range(len(H) - 1 - s, -1, -1):
        top = H[t + s]
        if top.is_zero(): continue
        Bs = [shift(b, t, p) for b in B]
        H = [h * Bs[s] for h in H]
        for j in range(s + 1): H[t + j] -= top * Bs[j]
        H = H[:t + s]
    H = H[:s]
    while H and H[-1].is_zero(): H.pop()
    g = None
    for h in H:
        if not h.is_zero(): g = h if g is None else g.gcd(h)
    return [h // g for h in H] if g is not None else []

def gcrd(A, B, p):
    while B:
        A, B = B, rrem(A, B, p)
    return A

p = int(sys.argv[2]); z = np.load(sys.argv[1]); arr = z['coefficients'] if 'coefficients' in z.files else z['Y']
P = polys(arr, p)
ops = {lab: polys([[int(c) for c in row] for row in co], p) for lab, co in core.COMPS}
for f in glob.glob(f'comp/G*_p{p}.npz'):
    ops['G31' if 'G31_' in f else 'G211'] = polys(np.load(f)['P'], p)
o = lambda X: len(X) - 1
for lab in ('22', 'G211', 'G31', '4', '1111', '211'):
    print(f'ord gcrd(P, {lab}) = {o(gcrd(P, ops[lab], p))}  (ord {lab} = {o(ops[lab])})', flush=True)
for a, b in (('22', 'G211'), ('22', 'G31'), ('G211', 'G31'), ('4', 'G211'), ('4', '22'), ('1111', 'G211'), ('1111', '22')):
    print(f'ord gcrd({a}, {b}) = {o(gcrd(ops[a], ops[b], p))}', flush=True)
