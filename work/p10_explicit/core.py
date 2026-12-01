"""Mod-p evaluation of the projected solution space of the five proved component recurrences of A264947.
W(n0)[l, (sigma,k)] = value at n0+l of the k-th fundamental solution of recurrence sigma (initial e_k at n0..n0+r-1).
"""
import json, numpy as np
from pathlib import Path
import flint
BASE = Path(__file__).resolve().parents[2]/'solutions/P10_A264947/certificates/research/continuation_10_14/global10/recurrence_spec.json'
_spec = json.load(open(BASE))
COMPS = [(c['label'], [[int(t) for t in poly] for poly in c['coefficients']]) for c in _spec['components']]
ORDERS = [len(c)-1 for _, c in COMPS]
R = sum(ORDERS)   # 416

def coeffs_mod(p):
    out = []
    for lab, c in COMPS:
        deg = max(len(x) for x in c)
        M = np.zeros((len(c), deg), dtype=np.int64)
        for j, poly in enumerate(c):
            for k, t in enumerate(poly): M[j, k] = t % p
        out.append(M)
    return out

def horner(M, ns, p):
    # M: (r+1, deg+1) ascending; ns: int64 array -> (r+1, len(ns))
    acc = np.zeros((M.shape[0], len(ns)), dtype=np.int64)
    for k in range(M.shape[1]-1, -1, -1):
        acc = (acc * ns[None, :] + M[:, k:k+1]) % p
    return acc

def window_matrix(n0, p, L=R+1, cm=None):
    """Return W (L x R) mod p as int64, or None if a leading coeff vanishes."""
    assert p < 2**31
    split = p >= 2**27
    cm = cm or coeffs_mod(p)
    cols = []
    for M in cm:
        r = M.shape[0]-1
        ns = (np.arange(n0, n0+L) % p).astype(np.int64)
        C = horner(M, ns, p)            # C[j, i] = c_j(n0+i)
        S = np.zeros((r, L+r), dtype=np.int64)
        S[:, :r] = np.eye(r, dtype=np.int64)
        for i in range(L - r):
            lc = int(C[r, i])
            if lc == 0: return None
            inv = pow(lc, -1, p)
            if split:
                c = C[:r, i]; lo = c & 0xFFFF; hi = c >> 16
                blk = S[:, i:i+r]
                v = ((blk @ lo) % p + ((blk @ hi) % p) * 65536) % p
            else:
                v = (S[:, i:i+r] @ C[:r, i]) % p
            S[:, i+r] = (-v * inv) % p
        cols.append(S[:, :L].T)
    return np.concatenate(cols, axis=1)

def to_nmod(A, p):
    return flint.nmod_mat(A.shape[0], A.shape[1], [int(x) for x in A.ravel()], p)
