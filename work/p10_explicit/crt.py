"""CRT and common-denominator reconstruction of a projective operator or quotient.

Normalize every fitting image at the same nonzero coordinate before CRT. A
short row of the sampled congruence lattice may then give the denominator of
the normalized rational vector. Apply it to the full array, center, take its
primitive part, and check projective equality at the held-out primes. Final
acceptance requires an exact integer verification.

usage: python crt.py [--holdout 2] [--out Yint.npy] [--pattern 'Y256_p*.npz'] [--k 12] [--margin 64]
       python crt.py --pattern 'xq/X_Y256_p*.npz' --out Xint.npy
"""
import glob, argparse, math, random, numpy as np
from flint import fmpz, fmpz_mat


def centered(x, M):
    x %= M
    return x - M if x > M // 2 else x


def read_image(path):
    with np.load(path, allow_pickle=False) as archive:
        p = int(archive['p'])
        if 'Y' in archive:
            values = archive['Y']
        else:
            # quotient31.py can also save bases and edge-only projections.
            # Only a complete quotient of a single canonical row fits this CLI.
            from verify661_local import EXPECTED
            images = archive['X']
            count = int(archive['order']) - EXPECTED['31'][0] + 1
            if (not bool(archive['canonical']) or images.ndim != 3
                    or images.shape[:2] != (1, count)
                    or not np.array_equal(archive['shifts'], np.arange(count))):
                raise ValueError(f'{path}: expected a complete single canonical quotient')
            values = images[0]
        if (p < 2 or not fmpz(p).is_prime() or values.ndim != 2 or not values.size
                or values.dtype.kind not in 'iu' or values.min() < 0 or values.max() >= p
                or not values.any()):
            raise ValueError(f'{path}: invalid prime or modular operator array')
    return p, values


def projective_mismatches(candidate, image, p):
    # A holdout may kill the fitting pivot even for a correct primitive lift.
    # Choose its comparison coordinate independently and check every entry.
    v = candidate % p
    common = np.flatnonzero((v != 0) & (image != 0))
    if not len(common):
        return image.size
    j = common[-1]
    scale = int(v.flat[j]) * pow(int(image.flat[j]), -1, p) % p
    return np.count_nonzero(v != (image.astype(object) * scale) % p)


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--holdout', type=int, default=2); ap.add_argument('--out')
    ap.add_argument('--pattern', default='Y256_p*.npz'); ap.add_argument('--k', type=int, default=12)
    ap.add_argument('--margin', type=int, default=64); ap.add_argument('--tries', type=int, default=3)
    a = ap.parse_args()
    files = sorted(glob.glob(a.pattern))
    if not files or not 0 <= a.holdout < len(files) or min(a.k, a.tries) < 1 or a.margin < 0:
        ap.error('need fitting images, positive k and tries, and nonnegative holdout and margin')
    ps, data = zip(*(read_image(f) for f in files))
    if len(set(ps)) != len(ps) or len({y.shape for y in data}) != 1:
        ap.error('expected distinct primes and equally shaped images')
    use, hold = list(range(len(ps) - a.holdout)), list(range(len(ps) - a.holdout, len(ps)))
    shape = data[0].shape
    common = np.ones(shape, dtype=bool)
    for i in use:
        common &= data[i] != 0
    pivots = np.flatnonzero(common)
    if not len(pivots):
        ap.error('no common nonzero fitting coordinate; select a compatible subset of primes')
    anchor = int(pivots[-1])
    print('fitting pivot (shift, power):', divmod(anchor, shape[1]), flush=True)
    M = 1
    vals = np.zeros(shape, dtype=object)
    for i in use:
        p = ps[i]; Y = data[i].astype(object)
        pivot = int(Y.flat[anchor])
        if pivot != 1:
            Y = Y * pow(pivot, -1, p) % p
        inv = pow(M % p, -1, p)
        vals = vals + M * (((Y - vals) % p) * inv % p)
        M *= p
    flat = [int(v) for v in vals.ravel()]
    nz = [i for i, v in enumerate(flat) if v]
    sampled = [i for i in nz if i != anchor]
    print(f'{len(use)} primes, modulus {M.bit_length()} bits; holdout {len(hold)}; nonzero coords {len(nz)}',
          flush=True)
    rng = random.Random(1)
    best = None
    for t in range(a.tries):
        idx = rng.sample(sampled, min(a.k, len(sampled)))
        k = len(idx)
        B = [[1] + [flat[i] for i in idx]] + [[0] * (j + 1) + [M] + [0] * (k - j - 1) for j in range(k)]
        R = fmpz_mat(B).lll()
        for r in range(R.nrows()):
            d = abs(int(R[r, 0]))
            if d % M == 0: continue
            ints = [centered(d * v, M) for v in flat]
            hb = max(abs(x).bit_length() for x in ints)
            if best is None or hb < best[0]: best = (hb, d, ints)
            break
    if best is None:
        print(f'reconstructed 0; failed {len(nz)}', flush=True)
        return
    hb, d, ints = best
    ok = hb + a.margin < M.bit_length()
    print(f'common denominator {d.bit_length()} bits; max |d*v| {hb} bits; '
          f'{"plausible" if ok else "not yet (need more primes)"}', flush=True)
    fails = 0 if ok else len(nz)
    print(f'reconstructed {len(nz) if ok else 0}; failed {fails}', flush=True)
    if not ok: return
    g = 0
    for x in ints: g = math.gcd(g, x)
    ints = [x // g for x in ints]
    piv = max(i for i, x in enumerate(ints) if x)       # pivot = last nonzero in raveled order (top l, top m)
    if ints[piv] < 0: ints = [-x for x in ints]
    H = max(abs(x).bit_length() for x in ints)
    print(f'primitive integer operator: height {H} bits', flush=True)
    candidate = np.array(ints, dtype=object).reshape(shape)
    # If content division removed a fitting prime, its original congruence
    # does not survive cancellation automatically.
    for i in use:
        if g % ps[i] == 0 and projective_mismatches(candidate, data[i], ps[i]):
            print(f'primitive candidate rejected by fitting prime {ps[i]}', flush=True)
            return
    allok = True
    for h in hold:
        p = ps[h]
        bad = projective_mismatches(candidate, data[h], p)
        allok &= bad == 0
        print(f'holdout p={p}: {bad} mismatches among {len(ints)} coordinates', flush=True)
    if allok and a.out:
        np.save(a.out, candidate, allow_pickle=True)
        print('integer operator saved', a.out, 'height bits', H, flush=True)


if __name__ == '__main__':
    main()
