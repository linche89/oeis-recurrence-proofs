"""Read the type-4 Hermite witnesses as integer polynomials over one denominator per row.

The input coefficients are in Q(t)[y]. For each three-component form compute
the least common denominator in Z[t] and check all divisions exactly.
"""
from functools import reduce
import hashlib
import json
import math
from pathlib import Path


ROOT = (Path(__file__).resolve().parents[2] / "certificates" / "research" /
        "continuation_10_14" / "recurrence10")


def archive(name, digest):
    raw = (ROOT / name).read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"unexpected archive {name}")
    return json.loads(raw)


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def quotient(p, q):
    if not q or not q[-1]:
        raise ValueError("invalid polynomial divisor")
    rem = p.copy()
    result = [0] * max(0, len(p) - len(q) + 1)
    while len(rem) >= len(q):
        shift = len(rem) - len(q)
        c, r = divmod(rem[-1], q[-1])
        if r:
            raise ValueError("nonintegral multiplier")
        result[shift] = c
        for i, x in enumerate(q):
            rem[i + shift] -= c*x
        trim(rem)
    if rem:
        raise ValueError("denominator does not divide the common denominator")
    return result


def mul(p, q):
    if not p or not q:
        return []
    result = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            result[i + j] += x*y
    return trim(result)


def primitive(p):
    content = math.gcd(*p)
    if not content:
        return []
    if p[-1] < 0:
        content = -content
    return [c // content for c in p]


def gcd_poly(p, q):
    while q:
        rem = p.copy()
        while len(rem) >= len(q):
            shift = len(rem) - len(q)
            lead = rem[-1]
            rem = [c*q[-1] for c in rem]
            for i, c in enumerate(q):
                rem[shift + i] -= lead*c
            rem = primitive(trim(rem))
        p, q = q, rem
    return p


def integral_rows(rows):
    denominators = {tuple(den) for row in rows for num, den in row if num}
    if not denominators:
        return [1], [[[] for _ in row] for row in rows]
    content = math.lcm(*(math.gcd(*d) for d in denominators))
    shapes = sorted({tuple(primitive(d)) for d in denominators}, key=lambda d: (len(d), d))
    def lcm_poly(p, shape):
        q = list(shape)
        return mul(quotient(p, gcd_poly(p, q)), q)
    den = [c*content for c in reduce(lcm_poly, shapes, [1])]
    multipliers = {d: quotient(den, d) for d in denominators}
    return den, [[mul(num, multipliers[tuple(d)]) if num else [] for num, d in row]
                 for row in rows]


def line(rows):
    # Empty polynomials use the explicit zero coefficient.
    return ";".join(",".join(map(str, row or [0])) for row in rows)


def main():
    cert = archive("orbit4_certificate.json",
                   "791500b2c2ab1898fd243cfec46ad37d34538799adb572809595c58818671ada")
    op = archive("orbit4_operator.json",
                 "8ade65bfc206870ecac8cf69750274b32ba70e01301ed0dece9687bf4fbf8389")
    forms = {f["name"]: f for f in cert["forms"]}
    names = ["binit", "f0", *(v for i in range(6) for v in (f"b{i}", f"f{i+1}"))]
    if len(forms) != len(names) or len(cert["relation"]) != 13 or len(op["coefficients"]) != 7:
        raise ValueError("unexpected Hermite certificate shape")
    form_denominators = {}
    for name in names:
        f = forms[name]
        if len(f["numerator"]) != 3 or f["G_power"] != (2 if name == "binit" else 1):
            raise ValueError(f"unexpected basis or pole order for {name}")
        den, rows = integral_rows(f["numerator"])
        form_denominators[name] = den
        print(line([den]))
        for row in rows:
            print(line(row))
    operator = [list(map(int, row)) for row in op["coefficients"]]
    for row in operator:
        print(line([row]))
    # Clearing this denominator once keeps the final 13-term identity small.
    weights = [(p, form_denominators[f"f{k}"]) for k, p in enumerate(operator)]
    weights.extend((mul(num, operator[-1]), den) for num, den in cert["relation"][7:])
    den, (weight_row,) = integral_rows([weights])
    print(line([den]))
    for w in weight_row:
        print(line([w]))


if __name__ == "__main__":
    main()
