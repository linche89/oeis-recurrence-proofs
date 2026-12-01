"""Independent checks of the order-41 integer recurrence (Claude side)."""
import gzip, json, glob, sys, numpy as np
from flint import fmpz_poly, nmod_poly, fmpz
ROOT = 'solutions/P10_A264947/certificates/'
d = json.load(gzip.open(ROOT + 'actual41_primitive.json.gz', 'rt'))
C = [[int(x, 16) for x in row] for row in d['coefficients']]
r = len(C) - 1
P = [fmpz_poly(row) for row in C]
print('order', r, 'degree', max(p.degree() for p in P), 'height', max(abs(x).bit_length() for row in C for x in row))
g = 0
for row in C:
    for x in row: g = __import__('math').gcd(g, x)
print('content gcd =', g)
# (A) OEIS b-file, exact integers
a = {}
for line in open(ROOT + 'oeis_b264947.txt'):
    s = line.split()
    if len(s) == 2 and not line.startswith('#'): a[int(s[0])] = int(s[1])
N = max(a)
bad = [n for n in range(1, N - r + 1) if sum(P[j](n) * a[n + j] for j in range(r + 1)) != 0]
print(f'(A) OEIS b-file n=1..{N}: exact residuals checked for n=1..{N-r}, nonzero at {bad}')
# (B) independent residues mod 65521 and 1e9+7 (counting files)
for fn, p in (('terms_mod_65521_extended.txt', 65521), ('terms_mod_1000000007.txt', 1000000007)):
    t = {}
    for line in open(ROOT + 'research/continuation_10_14/combinatorics10/' + fn):
        s = line.split()
        if len(s) == 2: t[int(s[0])] = int(s[1]) % p
    Pp = [nmod_poly([x % p for x in row], p) for row in C]
    M = max(t)
    nb = sum(1 for n in range(1, M - r + 1) if sum(int(Pp[j](n)) * t[n + j] for j in range(r + 1)) % p)
    print(f'(B) {fn}: n=1..{M-r} checked mod {p}: {nb} nonzero')
# (D) leading coefficient: integer roots
lead = P[r]
fac = lead.factor()
lin = [f for f, e in fac[1] if f.degree() == 1]
roots = [-int(f[0]) // int(f[1]) for f in lin if int(f[0]) % int(f[1]) == 0]
print('(D) leading coefficient degree', lead.degree(), '; integer roots:', sorted(roots), '; nonneg:', [x for x in roots if x >= 0])
print('    irreducible factor degrees:', sorted(f.degree() for f, e in fac[1])[-10:], 'count', len(fac[1]))
