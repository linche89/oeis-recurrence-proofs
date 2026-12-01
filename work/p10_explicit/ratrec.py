import flint, random

class Tree:
    """Subproduct tree over points xs (mod p)."""
    def __init__(self, xs, ctx):
        self.ctx = ctx; X = ctx.gen()
        level = [X - x for x in xs]; self.levels = [level]
        while len(level) > 1:
            nxt = [level[i]*level[i+1] if i+1 < len(level) else level[i] for i in range(0, len(level), 2)]
            self.levels.append(nxt); level = nxt
        self.M = level[0]
        self.xs = xs
        dM = self.M.derivative()
        self.dMvals = dM.multipoint_evaluate([ctx.modulus().__class__(x) if False else x for x in xs]) if hasattr(dM,'multipoint_evaluate') else [dM(x) for x in xs]

    def interpolate(self, ys):
        ctx = self.ctx
        cur = [ctx(int(y) * pow(int(d), -1, ctx.modulus())) for y, d in zip(ys, self.dMvals)]
        for lvl in range(len(self.levels)-1):
            L = self.levels[lvl]; nxt = []
            for i in range(0, len(cur), 2):
                if i+1 < len(cur): nxt.append(cur[i]*L[i+1] + cur[i+1]*L[i])
                else: nxt.append(cur[i])
            cur = nxt
        return cur[0]

def ratrec_poly(M, f, K, degN=None):
    """Euclid on (M,f): return (N,D) at first remainder with deg < degN (default K//2)."""
    ctx = None
    stop = K // 2 if degN is None else degN
    r0, r1 = M, f
    t0, t1 = M - M, M - M + 1
    while r1.degree() >= stop:
        q, r = divmod(r0, r1)
        r0, r1 = r1, r
        t0, t1 = t1, t0 - q * t1
    return r1, t1

if __name__ == '__main__':
    p = 134217689; ctx = flint.fmpz_mod_poly_ctx(p)
    N0 = ctx([random.randrange(p) for _ in range(301)]); D0 = ctx([random.randrange(p) for _ in range(300)] + [1])
    xs = list(range(5000, 5000+700)); ys = [N0(x) / D0(x) for x in xs]
    T = Tree(xs, ctx); f = T.interpolate([int(y) for y in ys])
    assert all(f(x) == y for x, y in zip(xs[:20], ys[:20]))
    N, D = ratrec_poly(T.M, f, len(xs))
    lc = D.leading_coefficient(); N, D = N / lc, D / lc
    print('degN', N.degree(), 'degD', D.degree(), 'match', N == N0 and D == D0)

def denominator_bm(T, F, K, margin=None):
    margin = margin if margin is not None else max(10, K//20)
    """Denominator D of the rational function interpolated by F on the K tree points, via BM on the
    Laurent expansion of F/M at infinity. Returns monic D (or None if undetermined)."""
    ctx = T.ctx
    revF = ctx(list(reversed(F.coeffs() + [0]*(K - len(F.coeffs())))))
    revM = ctx(list(reversed(T.M.coeffs())))
    s = (revF * revM.inverse_series_trunc(K)).truncate(K)
    seq = s.coeffs() + [0]*(K - len(s.coeffs()))
    seq = seq[:K - margin]
    mp_ = ctx.minpoly(seq)
    if 2*mp_.degree() > len(seq) - 4: return None
    return mp_

def ratrec_bm(T, F, K, margin=None):
    margin = margin if margin is not None else max(10, K//20)
    D = denominator_bm(T, F, K, margin)
    if D is None: return None, None
    for cand in (D, D.reverse()):
        N = (cand * F) % T.M
        if N.degree() < K - cand.degree() - margin//2:
            return N, cand
    return None, D
