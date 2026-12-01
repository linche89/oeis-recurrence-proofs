"""Original type-31 pole, normalized color quartic, spectral amplitude and connections.

The integer polynomial D here is 16 times the physical discriminant. Elliptic
connections are homogeneous in D. Both archived directions have denominator 4tG.
"""
import hashlib
import json
from pathlib import Path

from read_type4_connection import VARS, add, decode, emit, exact_quotient, mul, power


ROOT = (Path(__file__).resolve().parents[2] / "certificates" / "research" /
        "continuation_10_14" / "spectral31")


def archive(name, digest):
    raw = (ROOT / name).read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"unexpected type-31 archive {name}")
    return json.loads(raw)


def read(s):
    return decode(s.replace("r", "y"))


def clear(s, den):
    p, q = read(s)
    m = exact_quotient(den, q)
    if m is None:
        raise ValueError("unexpected rational denominator")
    return mul(p, m)


def components(p, degree):
    if max(m[0] for m in p) != degree:
        raise ValueError("unexpected X degree")
    for i in range(degree+1):
        emit({(0, r, t): v for (x, r, t), v in p.items() if x == i})


def main():
    data = archive("connection.json", "83278328e8d56887bb2f7fcc44f234129888efac3641c2f82abddd0548878947")
    poles = archive("poles.json", "1b8bb50b96b561e3f3c1f46be7022e6a4864d28f340f624f87a0bdfe65c25ed3")
    G = clear(poles["G"], read("1")[0])
    emit(G)
    components(clear(data["Delta"], read("16")[0]), 4)
    # Doubled numerators and denominators avoid fractional coefficients of f.
    e, f2 = "(1+r+r**2+3*t)", "(-(1+r)*(r+3*t))"
    b1 = f"(2*X+4*{e}+3*{f2}+8*r*t)"
    d1 = f"(8-4*{e}-2*{f2})"
    br = f"(2*X*r**2+4*{e}*r+3*{f2}+8*t)"
    dr = f"(8*r**3-4*{e}*r-2*{f2})"
    J = "(r-1)*(r-3*t+2)*(2*r**2+r-3*t)"
    components(read(f"{J}*{b1}**3*{br}")[0], 4)
    emit(read(f"2*r*{d1}**3*{dr}")[0])
    den = mul(G, read("4*t")[0])
    for axis in ("r", "t"):
        entries = data["connections"][axis]
        primitives = data["certificates"][axis]
        if len(entries) != 3 or len(primitives) != 3:
            raise ValueError("expected three basis vectors")
        for row, prim in zip(entries, primitives):
            if len(row) != 3:
                raise ValueError("expected three connection entries")
            n = {}
            for j, s in enumerate(row):
                n = add(n, mul(power(VARS["X"], j), clear(s, den)))
            emit(n)
            emit(clear(prim, den))


if __name__ == "__main__":
    main()
