"""Numpy-vectorized version of double.py (same mathematics, p < 2^31).

usage: python double_np.py op406_p<p>.npz K out.npz
"""
import sys, time, numpy as np
from flint import nmod_poly
from verify_adjacent import TaylorShift, adjacent_data, load_operator


def to_arr(polys, D):
    A = np.zeros((len(polys), D + 1), dtype=np.int64)
    for j, f in enumerate(polys):
        cs = [int(x) for x in f.coeffs()]
        A[j, :len(cs)] = cs
    return A


def col_degrees(A):
    nz = A != 0
    any_ = nz.any(axis=1)
    last = A.shape[1] - 1 - np.argmax(nz[:, ::-1], axis=1)
    return np.where(any_, last, -1)


def lead(A):
    cd = col_degrees(A); d = cd.max()
    if d < 0: return -1, -1, cd
    j = int(np.nonzero(cd == d)[0][-1])
    return j, int(d), cd


def weak_popov(rows, p):
    rows = [A for A in rows if (A != 0).any()]
    info = [lead(A) for A in rows]
    owner = {}; alive = [True] * len(rows); pending = list(range(len(rows)))
    while pending:
        i = pending.pop()
        if not alive[i]: continue
        while True:
            j, d, cd = info[i]
            if j < 0: alive[i] = False; break
            h = owner.get(j)
            if h is None or h == i: owner[j] = i; break
            if d < info[h][2][j]:
                owner[j] = i; i, h = h, i
            j_ = j; di = info[i][2][j_]; dh = info[h][2][j_]
            e = int(di - dh)
            q = int(rows[i][j_, di]) * pow(int(rows[h][j_, dh]), -1, p) % p
            Dh = rows[h].shape[1]
            # rows[i][:, e:e+Dh] -= q * rows[h]
            seg = rows[i][:, e:e + Dh]
            m = min(seg.shape[1], Dh)
            rows[i][:, e:e + m] = (seg[:, :m] - q * rows[h][:, :m]) % p
            info[i] = lead(rows[i])
    out = []
    for A, al, inf in zip(rows, alive, info):
        if al:
            d = inf[1]; out.append(np.ascontiguousarray(A[:, :d + 1]))
    return out


def widen(A, W, D):
    B = np.zeros((W, D + 1), dtype=np.int64); B[:A.shape[0], :min(A.shape[1], D + 1)] = A[:, :D + 1]
    return B


def shift_op(A, a, shift, p, W, D):
    """S^a Y: coefficient l becomes Y_{l-a}(n+a)."""
    B = np.zeros((W, D + 1), dtype=np.int64)
    for l in range(A.shape[0]):
        if A[l].any():
            f = nmod_poly([int(x) for x in A[l]], p)
            cs = [int(x) for x in shift(f, a).coeffs()]
            B[l + a, :len(cs)] = cs
    return B


def combine(Ra, Rb, a, shift, p, order, k):
    W = order + 1 + k
    D = max(max(A.shape[1] for A in Ra), max(A.shape[1] for A in Rb)) - 1
    rows = [widen(A, W, D) for A in Ra] + [shift_op(A, a, shift, p, W, D) for A in Rb]
    return weak_popov(rows, p)


SWITCH = 16


def main():
    path, K, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    t0 = time.time()
    p, L = load_operator(path)
    assert p < 2**31
    order = len(L) - 1; d = max(f.degree() for f in L)
    shift = TaylorShift(d + 50, p)
    G, c = adjacent_data(L, shift)
    z = L[0] * 0
    B1 = []
    for j in range(order + 2):
        num = (shift(L[j - 1]) if j > 0 else z) - (c * L[j] if j <= order else z)
        qq, rr = divmod(num, G); assert rr.is_zero(), j
        B1.append(qq)
    import double as dfl
    # early stages with flint rows (high degree, few rows)
    Rf = dfl.weak_popov([L + [z], B1], p); k = 1
    while 2 * k <= min(K, SWITCH):
        w = order + 1 + 2 * k
        Rf = dfl.weak_popov(dfl.pad(Rf, w) + dfl.shift_rows(Rf, k, shift, w), p); k *= 2
        print(f'p={p} k={k} (flint) min {min(dfl.degv(r) for r in Rf)}  {time.time()-t0:.1f}s', flush=True)
    Dk = max(dfl.degv(r) for r in Rf)
    bases = {k: [to_arr(r, dfl.degv(r)) for r in Rf]}
    degs = lambda R: sorted(A.shape[1] - 1 for A in R)
    shift = TaylorShift(Dk + 2, p)
    while 2 * k <= K:
        bases[2 * k] = combine(bases[k], bases[k], k, shift, p, order, 2 * k); k *= 2
        ds = degs(bases[k]); assert sum(ds) == d + 33 * k, (k, sum(ds))
        print(f'k={k}: rows {len(ds)} sum {sum(ds)} min {ds[0]} max {ds[-1]}  {time.time()-t0:.1f}s', flush=True)
    cur, rem, b = k, K - k, k // 2
    assert rem == 0 or b in bases, 'K must be a power of two for the hybrid chain'
    while rem > 0:
        while b > rem: b //= 2
        bases[cur + b] = combine(bases[cur], bases[b], cur, shift, p, order, cur + b)
        cur += b; rem -= b
        ds = degs(bases[cur]); assert sum(ds) == d + 33 * cur, (cur, sum(ds))
        print(f'k={cur}: rows {len(ds)} sum {sum(ds)} min {ds[0]} max {ds[-1]}  {time.time()-t0:.1f}s', flush=True)
    R = bases[K]; Dm = max(A.shape[1] for A in R) - 1; W = order + 1 + K
    arr = np.stack([widen(A, W, Dm) for A in R])
    np.savez_compressed(out, p=p, K=K, degs=np.array([A.shape[1] - 1 for A in R]), B=arr)
    print('saved', out, arr.shape, f'{time.time()-t0:.1f}s', flush=True)


if __name__ == '__main__':
    main()
