"""Probe fixed windows of the compact common right factors without using a(n).

python probe_period_gcrd.py --prime 1000003 --start 1000
python probe_period_gcrd.py --prime 134217689 --start 1000 --samples 1000 --out samples.npz
Each compact block first intersects the original recurrence solution space
with the first-order desingularization before combining the reduced spaces.
All ranks printed by this script are at the specified regular finite-field
specialization; the period-order proof supplies the characteristic-zero bounds.
"""

import argparse
import json
from math import gcd
from pathlib import Path

import numpy as np
from flint import fmpz, fmpz_poly, nmod_mat, nmod_poly

from desingularize_period import DATA, primitive_euler


def integer_prolongation(label):
    """Return full-g first-step forward Mellin recurrence and primitive Euler divisor g.

    Clear the inverse modulo g by the unit Euler pivot, retaining polynomial
    coefficients of modest integer height for exact evaluations on old modes.
    """
    directory = {"31": "spectral31", "211": "combinatorics10"}[label]
    path = DATA / directory / f"orbit{label}_operator.json"
    a = primitive_euler(json.loads(path.read_text(encoding="utf8"))["coefficients"])
    t = fmpz_poly([0,1])
    b = [t*f.derivative()+(a[i-1] if i else 0) for i,f in enumerate(a)] + [a[-1]]
    a = a + [fmpz_poly([])]
    g = b[-1]
    for i in range(len(a)):
        for j in range(i):
            g = g.gcd(a[i]*b[j]-a[j]*b[i])
    g //= g.content()
    if g.degree() != {"31":233, "211":122}[label] or not g[0]:
        raise ArithmeticError("unexpected full determinantal factor")
    h = next(i for i,v in enumerate(a) if v.gcd(g).degree()==0)
    rows = []
    for v,w in zip(a,b):
        q,rem = divmod(a[h]*w-b[h]*v,g)
        if rem:
            raise ArithmeticError("first-order Euler remainder")
        rows.append(q)
    m = max(f.degree() for f in rows)
    rec = [sum((int(f[m-j])*(t+j)**i for i,f in enumerate(rows)), fmpz_poly([]))
           for j in range(m+1)]
    content = gcd(*(int(v.content()) for v in rec))
    return [v//content for v in rec], g


def euler_pair(label, p):
    directory = {"31": "spectral31", "211": "combinatorics10"}[label]
    path = DATA / directory / f"orbit{label}_operator.json"
    data = json.loads(path.read_text(encoding="utf8"))["coefficients"]
    a = [nmod_poly(list(map(int, f)), p) for f in primitive_euler(data)]
    z = nmod_poly([], p)
    t = nmod_poly([0, 1], p)
    b = [t*f.derivative()+(a[j-1] if j else z) for j,f in enumerate(a)] + [a[-1]]
    a.append(z)
    g = b[-1]
    for i in range(len(a)):
        for j in range(i):
            g = g.gcd(a[i]*b[j]-a[j]*b[i])
    expected = {"31": 233, "211": 122}[label]
    if g.degree() != expected:
        raise ValueError(f"bad modular divisor at p={p}")
    for i, f in enumerate(a):
        d, u, _ = f.xgcd(g)
        if d.is_one():
            c = (b[i]*u) % g
            break
    else:
        raise ValueError("no modular unit pivot")
    new = []
    for v,w in zip(a,b):
        q, rem = divmod(w-c*v, g)
        if rem:
            raise ArithmeticError("desingularization remainder")
        new.append(q)
    return a[:-1], new


def euler_values(a, origin, count, p):
    """At start n and shift j evaluate the coefficient polynomial in n+j."""
    m = max(v.degree() for v in a)
    exps = np.arange(origin, origin+count, dtype=np.int64)[:, None]
    exps = (exps+np.arange(m+1, dtype=np.int64)) % p
    values = np.zeros_like(exps)
    for v in reversed(a):
        degrees = np.array([int(v[m-j]) for j in range(m+1)], dtype=np.int64)
        values = (values * exps + degrees) % p
    return values


def standard_values(polynomials, origin, count, p):
    order = len(polynomials)-1
    points = np.arange(origin, origin+count, dtype=np.int64)[:,None]%p
    values = np.zeros((count, order+1), dtype=np.int64)
    for k in reversed(range(max(map(len, polynomials)))):
        coefficients = [int(f[k])%p if k<len(f) else 0 for f in polynomials]
        values = (values*points + np.array(coefficients,dtype=np.int64))%p
    return values


def mod_dot(left, right, p):
    """Modular dot product for up to 270 terms and a prime below 2**31."""
    if left.shape[-1] * (p-1)**2 < 2**63:
        return (left @ right) % p
    low = (left & 65535) @ right
    high = (left >> 16) @ right
    return (low % p + (high % p)*65536) % p


def fundamental(values, p, initial=None):
    n, width = values.shape
    s = width-1
    if initial is None:
        initial = np.eye(s, dtype=np.int64)
    states = np.zeros((n+s,initial.shape[1]),dtype=np.int64)
    states[:s] = initial
    for i, row in enumerate(values):
        if not row[-1] or not row[0]:
            raise ValueError(f"nonregular endpoint at relative shift {i}")
        states[s+i] = (-pow(int(row[-1]),-1,p) * mod_dot(row[:-1],states[i:i+s],p)) % p
    return states


def compact_window(old, constraints_ops, origin, length, p, expected):
    s = max(a.degree() for a in old)
    m = max(len(op)-1 for op in constraints_ops)
    # s independent unknown initial values for the original operator.
    # Including s+8 constraints supplies a surplus check on the other operator.
    n = s+8
    states = fundamental(euler_values(old, origin, n+m-s, p),p)
    constraints = []
    for op in constraints_ops:
        rows = standard_values(op, origin, n, p)
        constraints.extend(mod_dot(row,states[i:i+len(op)],p) for i,row in enumerate(rows))
    constraints = np.stack(constraints)
    ns, dimension = nmod_mat(constraints.tolist(),p).nullspace()
    if dimension != expected:
        raise ArithmeticError(f"unexpected compact dimension {dimension}; expected {expected}")
    ns = np.array(ns.tolist(),dtype=np.int64)[:,:dimension].copy()
    if length <= len(states):
        out = mod_dot(states[:length],ns,p)
    else:
        out = fundamental(euler_values(old,origin,length-s,p),p,ns)
    if nmod_mat(out[:dimension].tolist(),p).rank() != dimension:
        raise ArithmeticError("compact state pivot is singular")
    return out


def normalized_rows(joined, p, origin, count, rank):
    reduced, actual_rank = nmod_mat(joined[:rank].tolist(),p).rref()
    if actual_rank != rank:
        raise ValueError("initial scalar observation pivot is singular")
    pivots = [next(j for j in range(reduced.ncols()) if reduced[i,j]) for i in range(rank)]
    data = joined[:,pivots].copy()
    inverse = None
    xs, rows = [], []
    for i in range(count):
        if inverse is None:
            matrix = nmod_mat(data[i:i+rank].tolist(),p)
            if not matrix.det():
                continue
            inverse = np.array(matrix.inv().tolist(),dtype=np.int64)
        c = -mod_dot(data[i+rank],inverse,p) % p
        if np.any((mod_dot(c,joined[i:i+rank],p) + joined[i+rank]) % p):
            raise ArithmeticError(f"rank-{rank} relation fails on original columns at {origin+i}")
        xs.append(origin+i)
        rows.append(np.append(c,1))
        if c[0]:
            last = -inverse[:,0] * pow(int(c[0]),-1,p) % p
            inverse[:,:-1] = (inverse[:,1:] + last[:,None]*c[None,1:]) % p
            inverse[:,-1] = last
        else:
            inverse = None
    return np.array(xs,dtype=np.int64), np.array(rows,dtype=np.int64)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--prime",type=int,default=1000003)
    ap.add_argument("--start",type=int,default=1000)
    ap.add_argument("--length",type=int,default=80)
    ap.add_argument("--samples",type=int,default=0,help="number of base points for the monic scalar row")
    ap.add_argument("--fifth",action="store_true",help="also constrain type 211 by its fifth prolongation")
    ap.add_argument("--out",type=Path,help="write modular p, xs and normalized vals to a new npz")
    args=ap.parse_args()
    p, start, length = args.prime,args.start,args.length
    if not fmpz(p).is_prime() or not 2 <= p < 2**31:
        raise ValueError("need a prime small enough for signed int64 dot products")
    if args.samples < 0 or bool(args.out) != bool(args.samples):
        raise ValueError("supply --out and positive --samples together")
    if (args.out is not None and (args.out.exists() or args.out.suffix.lower() != ".npz")):
        raise ValueError("choose a new .npz output file")
    if args.samples:
        length=max(length,args.samples+61)
    if length < 62:
        raise ValueError("use at least 62 output rows")
    original={r["label"]:r["coefficients"] for r in json.loads(
        (DATA/"global10"/"recurrence_spec.json").read_text(encoding="utf8"))["components"]}
    blocks=[]
    for label in ("4","31","22","211","1111"):
        if label in ("31","211"):
            a,_=euler_pair(label,p)
            new,g=integer_prolongation(label)
            if not int(g.leading_coefficient())%p or not int(g[0])%p:
                raise ArithmeticError("divisor loses an endpoint modulo the witness prime")
            constraints_ops = [[list(map(int,c)) for c in new]]
            compact_rank = {"31":20,"211":23}[label]
            if label=="211" and args.fifth:
                from verify_fifth_prolongation import fifth_euler_rows, mellin
                extra = mellin(fifth_euler_rows())
                constraints_ops.append([list(map(int,c)) for c in extra])
                compact_rank = 20
            block=compact_window(a,constraints_ops,start,length,p,compact_rank)
        else:
            op=original[label]
            block=fundamental(standard_values(op,start,length-len(op)+1,p),p)
        blocks.append(block)
        print(f"type={label} dimension={block.shape[1]}")
    joined=np.column_stack(blocks)
    rank=nmod_mat(joined[:max(62,args.length)].tolist(),p).rank()
    print(f"p={p} n={start} length={length} combined_rank={rank} "
          f"first_rows_rank={nmod_mat(joined[:rank].tolist(),p).rank()}")
    if args.samples:
        xs, vals = normalized_rows(joined,p,start,args.samples,rank)
        with args.out.open("xb") as dest:
            np.savez(dest,p=p,xs=xs,vals=vals)
        print(f"{len(xs)} regular scalar rows saved in {args.out}, "
              f"{args.samples-len(xs)} singular windows skipped")


if __name__ == "__main__":
    main()
