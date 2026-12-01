"""Clear denominators of the six archived type-211 connection rows and their primitives.

The original coordinates are (X,z,r). The Hermite certificate uses r=-3t,
so the t connection and its corresponding primitive both acquire a factor -3.
"""
import hashlib
import json
from pathlib import Path

from read_type4_connection import ONE, VARS, add, decode, emit, exact_quotient, mul, power, scale


def read(expr):
    return decode(expr.replace("z", "y").replace("r", "t"))


def specialize(p):
    return {m: c * (-3)**m[2] for m, c in p.items()}


def clear(expr, denominator):
    p, q = read(expr)
    multiple = exact_quotient(denominator, q)
    if multiple is None:
        raise ValueError("denominator does not divide the regular chart denominator")
    return mul(p, multiple)


def main():
    path = (Path(__file__).resolve().parents[2] / "certificates" / "research" /
            "continuation_10_14" / "combinatorics10" / "orbit211_connection_fast.json")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != "e30853fec01fe537719dba25ecd50c51e2c7a64803aff24c167cfce9a6bb4fd9":
        raise ValueError("unexpected type-211 connection archive")
    data = json.loads(raw)
    factors = ["r-1", "z", "z-r**2", "9*z-r**2", "3*z-r**2-2*r",
               "3*z-2*r**3-r**2", "12*z+r*(r+1)**2",
               "(r-3)**2*z-r**2*(r+1)**2", "(3*r-1)**2*z-r**2*(r+1)**2"]
    G = ONE
    for factor in factors:
        G = mul(G, read(factor)[0])
    emit(specialize(G))
    for axis, w, chain in [("z", "4*r", 1), ("r", "2*r**3", -3)]:
        den = mul(read(w)[0], G)
        entries = data["connections"][axis]
        primitives = data["certificates"][axis]
        if len(entries) != 3 or len(primitives) != 3:
            raise ValueError("expected three basis vectors")
        for row, prim in zip(entries, primitives):
            if len(row) != 3:
                raise ValueError("expected a three-component connection row")
            n = {}
            for i, expr in enumerate(row):
                n = add(n, mul(power(VARS["X"], i), clear(expr, den)))
            emit(specialize(scale(n, chain)))
            emit(specialize(scale(clear(prim, den), chain)))


if __name__ == "__main__":
    main()
