"""Reduced bases of M_k = {polynomial operators of order <= 406+k annihilating V} mod p, by doubling.

M_0 = <L>, M_1 = <L, B1> with B1 = (S - c) L / G   (G = gcd(a_0(n), a_406(n+1)), c = a_405(n+1)/a_406(n) mod G),
M_{a+b} = M_a + S^a M_b   (valid while no other shift collisions: verified for k <= 380 by verify_adjacent.py).
Rows are operator coefficient vectors over F_p[n]; reduction = Mulders-Storjohann weak Popov form.

usage: python double.py op406_p<p>.npz K out.npz      (computes M_K, K <= 380)
"""
import sys, time, numpy as np
from flint import nmod_poly
from verify_adjacent import TaylorShift, adjacent_data, load_operator


def degv(row):
    return max((f.degree() for f in row), default=-1)


def lead_pos(row):
    d = degv(row)
    if d < 0: return -1, -1
    for j in range(len(row) - 1, -1, -1):
        if row[j].degree() == d: return j, d


def weak_popov(rows, p, verbose=False):
    """Mulders-Storjohann; drops zero rows. rows: list of lists of nmod_poly (same width)."""
    rows = [r for r in rows if degv(r) >= 0]
    owner = {}          # leading position -> row index
    pending = list(range(len(rows)))
    alive = [True] * len(rows)
    steps = 0
    while pending:
        i = pending.pop()
        if not alive[i]: continue
        while True:
            j, d = lead_pos(rows[i])
            if j < 0:
                alive[i] = False; break
            h = owner.get(j)
            if h is None or h == i:
                owner[j] = i; break
            # clash between rows i and h at position j: reduce the one with larger degree there
            if rows[i][j].degree() < rows[h][j].degree():
                # i becomes the owner, h must be reduced
                owner[j] = i
                i, h = h, i
            e = rows[i][j].degree() - rows[h][j].degree()
            q = nmod_poly([0] * e + [int(rows[i][j].leading_coefficient()) * pow(int(rows[h][j].leading_coefficient()), -1, p) % p], p)
            rows[i] = [a - q * b for a, b in zip(rows[i], rows[h])]
            steps += 1
            if verbose and steps % 5000 == 0:
                print('   steps', steps, flush=True)
    return [r for r, al in zip(rows, alive) if al]


def shift_rows(rows, a, shift, width):
    """S^a * Y : coefficient l of S^a Y is Y_{l-a}(n+a)."""
    out = []
    for r in rows:
        z = r[0] * 0
        out.append([z] * a + [shift(f, a) if not f.is_zero() else z for f in r] + [z] * (width - a - len(r)))
    return out


def pad(rows, width):
    return [r + [r[0] * 0] * (width - len(r)) for r in rows]


def main():
    path, K, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    t0 = time.time()
    p, L = load_operator(path)
    order = len(L) - 1; d = max(f.degree() for f in L)
    shift = TaylorShift(d + 50, p)
    G, c = adjacent_data(L, shift)
    z = L[0] * 0
    # B1 = (S - c) L / G : coefficient j = (L_{j-1}(n+1) - c L_j(n)) / G
    B1 = []
    for j in range(order + 2):
        num = (shift(L[j - 1]) if j > 0 else z) - (c * L[j] if j <= order else z)
        qq, rr = divmod(num, G); assert rr.is_zero(), j
        B1.append(qq)
    print(f'p={p}: deg L={d}, deg B1={degv(B1)}  {time.time()-t0:.1f}s', flush=True)
    bases = {0: [L], 1: weak_popov([L + [z], B1], p)}
    print('k=1 degrees', sorted(degv(r) for r in bases[1]), f'{time.time()-t0:.1f}s', flush=True)
    # doubling chain and binary assembly
    k = 1
    while 2 * k <= K:
        w = order + 1 + 2 * k
        rows = pad(bases[k], w) + shift_rows(bases[k], k, shift, w)
        bases[2 * k] = weak_popov(rows, p)
        k *= 2
        ds = sorted(degv(r) for r in bases[k])
        print(f'k={k}: {len(bases[k])} rows, sum deg={sum(ds)} (expect {d + 33*k}), min={ds[0]}, max={ds[-1]}  {time.time()-t0:.1f}s', flush=True)
    cur = k
    rem = K - k
    b = k // 2
    while rem > 0:
        while b > rem: b //= 2
        w = order + 1 + cur + b
        rows = pad(bases[cur], w) + shift_rows(bases[b], cur, shift, w)
        bases[cur + b] = weak_popov(rows, p)
        cur += b; rem -= b
        ds = sorted(degv(r) for r in bases[cur])
        print(f'k={cur}: {len(bases[cur])} rows, sum deg={sum(ds)} (expect {d + 33*cur}), min={ds[0]}, max={ds[-1]}  {time.time()-t0:.1f}s', flush=True)
    R = bases[K]
    D = max(degv(r) for r in R); W = order + 1 + K
    arr = np.zeros((len(R), W, D + 1), dtype=np.int64)
    for i, r in enumerate(R):
        for j, f in enumerate(r):
            cs = [int(x) for x in f.coeffs()]
            arr[i, j, :len(cs)] = cs
    np.savez_compressed(out, p=p, K=K, degs=np.array([degv(r) for r in R]), B=arr)
    print('saved', out, arr.shape, f'{time.time()-t0:.1f}s')


if __name__ == '__main__':
    main()
