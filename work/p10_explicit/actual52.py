"""Modular image of the (order 52, degree 96) recurrence of A264947 itself.

For a prime p (3 < p < 2^31): generate a(n) mod p (GPT's generate_actual_terms.py), solve for
P = sum_{j<=52, k<=96} c[j,k] n^k S^j with (P a)(n) = 0 at n = 4..4+R-1, require a 1-dim kernel,
normalize c[52,96] = 1, and check the recurrence on all generated terms up to LAST.

usage: python actual52.py p [out.npz]          (or: python actual52.py --batch p1 p2 ... --procs N)
"""
import sys, time, subprocess, os, numpy as np
from flint import nmod_mat

ORD, DEG, START = 52, 96, 4
NCOL = (ORD + 1) * (DEG + 1)
R = NCOL + 300                  # fitting points
LAST = START + R + ORD + 1500   # extra terms for the out-of-sample check
GEN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'solutions', 'P10_A264947',
                   'code', 'independent', 'generate_actual_terms.py')
TERMS = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'terms52')


def terms(p):
    os.makedirs(TERMS, exist_ok=True)
    f = os.path.join(TERMS, f'a_p{p}.npy')
    if not os.path.exists(f):
        subprocess.run([sys.executable, GEN, '--prime', str(p), '--last', str(LAST), '--output', f],
                       check=True, capture_output=True)
    return np.load(f).astype(object)


def image(p):
    t0 = time.time()
    a = terms(p)
    rows = []
    for n in range(START, START + R):
        pw = [1]
        for _ in range(DEG): pw.append(pw[-1] * n % p)
        rows.extend(int(a[n + j]) * pw[k] % p for j in range(ORD + 1) for k in range(DEG + 1))
    M = nmod_mat(R, NCOL, rows, p)
    X, nullity = M.nullspace()
    if nullity != 1:
        return p, None, f'nullity {nullity}'
    v = [int(X[i, 0]) for i in range(NCOL)]
    c = np.array(v, dtype=np.int64).reshape(ORD + 1, DEG + 1)
    lead = int(c[ORD, DEG])
    if lead == 0:
        return p, None, 'leading coefficient c[52,96] vanishes mod p'
    inv = pow(lead, -1, p)
    c = np.array([[int(x) * inv % p for x in row] for row in c], dtype=np.int64)
    # out-of-sample check on every remaining n
    bad = 0
    for n in range(START + R, LAST - ORD + 1):
        s = 0
        for j in range(ORD + 1):
            pv = 0
            for k in range(DEG, -1, -1): pv = (pv * n + int(c[j, k])) % p
            s = (s + pv * int(a[n + j])) % p
        bad += s != 0
    if bad:
        return p, None, f'{bad} out-of-sample failures'
    return p, c, f'ok {time.time() - t0:.0f}s'


def main():
    if sys.argv[1] == '--batch':
        import multiprocessing as mp, psutil
        args = sys.argv[2:]
        procs = 8
        if '--procs' in args:
            i = args.index('--procs'); procs = int(args[i + 1]); args = args[:i] + args[i + 2:]
        ps = [int(x) for x in args]
        os.makedirs('img52', exist_ok=True)
        ps = [p for p in ps if not os.path.exists(f'img52/c52_p{p}.npz')]
        with mp.Pool(procs) as pool:
            for p, c, msg in pool.imap_unordered(image, ps):
                if c is not None: np.savez(f'img52/c52_p{p}.npz', p=p, Y=c)
                print(time.strftime('%H:%M:%S'), p, msg, flush=True)
        return
    p = int(sys.argv[1])
    p, c, msg = image(p)
    print(p, msg, flush=True)
    if c is not None and len(sys.argv) > 2: np.savez(sys.argv[2], p=p, Y=c)


if __name__ == '__main__':
    import psutil; psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)
    main()
