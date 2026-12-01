"""Construct and replay balanced first-step Mellin recurrences.

    python expand_period_recurrence.py --type 211 --write type211.json.gz
    python expand_period_recurrence.py --type 31  --verify type31.json.gz

The public file stores a differential multiplier and its full integer
recurrence, in ascending coefficient order and signed hexadecimal strings.
"""

import argparse
import gzip
import json
from math import gcd, lcm
from pathlib import Path

from flint import fmpz_mat, fmpz_poly, nmod_mat

from desingularize_period import DATA, T, ZERO, primitive_euler


def operators(label):
    directory = {"31": "spectral31", "211": "combinatorics10"}[label]
    source = DATA / directory / f"orbit{label}_operator.json"
    rows = primitive_euler(json.loads(source.read_text(encoding="utf-8"))["coefficients"])
    differentiated = [T*f.derivative() + (rows[i-1] if i else ZERO)
                      for i, f in enumerate(rows)] + [rows[-1]]
    rows = rows + [ZERO]
    if label == "211":
        factor, _ = max(differentiated[-1].factor()[1], key=lambda fm: fm[0].degree())
    else:
        factor = differentiated[-1]
        for i, row in enumerate(rows):
            for j in range(i):
                factor = factor.gcd(differentiated[j]*row - differentiated[i]*rows[j])
        factor = factor // factor.content()
    expected = {"31": (16, 253, 233), "211": (9, 145, 121)}[label]
    if (len(rows)-2, max(f.degree() for f in rows), factor.degree()) != expected:
        raise ArithmeticError(f"unexpected type-{label} operator")
    return rows, differentiated, factor


def multiplier(rows, differentiated, factor):
    column = next(i for i,c in enumerate(rows) if c.gcd(factor).degree() == 0)
    c, d = rows[column], differentiated[column]
    cap = factor.degree()//2
    out_degree = max(c.degree(), d.degree())+cap
    # A*d+B*c-F*h=0 at the unit pivot. These convolution entries
    # are the original small integers, without rational-function inversion.
    blocks = [(d,cap), (c,cap), (-factor,out_degree-factor.degree())]
    matrix = [[int(f[j-u]) if 0 <= j-u <= f.degree() else 0
               for f,deg in blocks for u in range(deg+1)]
              for j in range(out_degree+1)]
    p = 65521
    reduced, rank = nmod_mat([[a%p for a in row] for row in matrix],p).rref()
    if rank != len(matrix) or len(matrix[0]) != rank+1:
        raise ArithmeticError("pivot modular system does not have certified nullity one")
    pivots = [next(j for j in range(reduced.ncols()) if reduced[i,j]) for i in range(rank)]
    free, = set(range(rank+1))-set(pivots)
    square = fmpz_mat([[a[j] for j in pivots] for a in matrix])
    v = square.solve(fmpz_mat([[-a[free]] for a in matrix]))
    den = lcm(*(int(z.q) for z in v.entries()))
    vector = [den]*(rank+1)
    for j,z in zip(pivots, v.entries()):
        vector[j] = int(z.p)*(den//int(z.q))
    content = gcd(*vector)
    vector = [a//content for a in vector]
    a = fmpz_poly(vector[:cap+1])
    b = fmpz_poly(vector[cap+1:2*cap+2])
    if not a or a.degree()>cap or b.degree()>cap:
        raise ArithmeticError("invalid balanced multiplier")
    return a,b


def recurrence(rows, differentiated, factor, a, b):
    cap = factor.degree()//2
    if not a or max(a.degree(), b.degree())>cap:
        raise ArithmeticError("invalid first-order multiplier")
    new = []
    for c,d in zip(rows, differentiated):
        num=a*d+b*c
        q, rem=divmod(num, factor)
        if rem:
            raise ArithmeticError("nonzero differential remainder")
        new.append(q)
    order = max(f.degree() for f in new)
    if order>max(c.degree() for c in rows) + cap - factor.degree() or not new[-1]:
        raise ArithmeticError("unexpected differential product")
    rec=[sum((int(f[order-j])*(T+j)**k for k,f in enumerate(new)), ZERO)
         for j in range(order+1)]
    content = gcd(*(int(c.content()) for c in rec))
    if rec[-1].leading_coefficient()<0:
        content=-content
    return [q//content for q in rec]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--type", choices=["31","211"], required=True)
    files=parser.add_mutually_exclusive_group()
    files.add_argument("--write",type=Path)
    files.add_argument("--verify",type=Path)
    args=parser.parse_args()
    rows, differentiated,factor=operators(args.type)
    fmt=f"A264947-type{args.type}-balanced-euler-v1"
    if args.verify:
        with gzip.open(args.verify,"rt",encoding="ascii") as data:
            certificate=json.load(data)
        if certificate["format"]!=fmt:
            raise ValueError("unexpected certificate format")
        a,b=(fmpz_poly([int(x,16) for x in certificate[key]]) for key in ("A","B"))
    else:
        a,b=multiplier(rows,differentiated,factor)
    rec=recurrence(rows,differentiated,factor,a,b)
    encoded=[[format(int(x),"x") for x in q] for q in rec]
    if args.verify and encoded!=certificate["recurrence"]:
        raise ArithmeticError("expanded recurrence mismatch")
    if args.write:
        certificate={"format":fmt,"A":[format(int(x),"x") for x in a],
                     "B":[format(int(x),"x") for x in b],"recurrence":encoded}
        args.write.write_bytes(gzip.compress(json.dumps(certificate,separators=(",",":")).encode("ascii"),
                                             compresslevel=3,mtime=0))
    print(f"certified expanded type-{args.type} recurrence: order={len(rec)-1} "
          f"degree={max(q.degree() for q in rec)} "
          f"height_bits={max(abs(int(x)).bit_length() for q in rec for x in q)}")


if __name__=="__main__":
    main()
