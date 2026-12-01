"""Read selected original type-211 Hermite forms in the (z,t) coordinates."""
import hashlib
import json
import sys
from pathlib import Path

from read_type4_forms import integral_rows as pure_integral_rows, line, mul, quotient


def integral_rows(rows):
    # The large denominators in the last few rows share high-degree factors.
    # FLINT is optional. Both paths take the positive-leading integral lcm
    # and check every multiplier by exact polynomial division.
    try:
        from flint import fmpz_poly as Poly
    except ImportError:
        return pure_integral_rows(rows)
    denominators = {tuple(q) for row in rows for p, q in row if p}
    L = Poly([1])
    for den in sorted(denominators):
        q = Poly(list(den))
        multiple, rem = divmod(q, L.gcd(q))
        if rem:
            raise ValueError("invalid gcd")
        L *= multiple
    if L.leading_coefficient() < 0:
        L = -L
    factors = {}
    for den in denominators:
        factors[den], rem = divmod(L, Poly(list(den)))
        if rem:
            raise ValueError("invalid integral common denominator")
    return list(map(int, L)), [
        [list(map(int, Poly(p)*factors[tuple(q)])) if p else [] for p, q in row]
        for row in rows]


def emit_forms(path, cert_hash, op_hash, steps, terminal_count, transverse_scale, ordinary_scale, args):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != cert_hash:
        raise ValueError("unexpected Hermite archive")
    data = json.loads(raw)
    names = ["binit", "f0", *(v for k in range(steps) for v in (f"b{k}", f"f{k+1}"))]
    if [f["name"] for f in data["forms"]] != names or len(data["relation"]) != steps+1+terminal_count:
        raise ValueError("unexpected Hermite certificate shape")
    forms = {f["name"]: f for f in data["forms"]}
    denominators = {}
    terminal = "--terminal" in args
    for name in (n for n in args if not n.startswith("--")):
        f = forms[name]
        if len(f["numerator"]) != 3 or f["G_power"] != (2 if name == "binit" else 1):
            raise ValueError("unexpected elliptic basis or pole order")
        denominator, rows = integral_rows(f["numerator"])
        denominators[name] = denominator
        if not terminal:
            print(line([denominator]))
            for row in rows:
                print(line(row))
    if "--weights" in args:
        for k in range(steps):
            if f"b{k}" not in denominators:
                continue
            d = denominators[f"f{k}"]
            n = denominators[f"f{k+1}"]
            b = denominators[f"b{k}"]
            # Cancel the common scalar factors before multivariate normalization
            # before the multivariate check. Lean rechecks the three multiples.
            inputs = [mul(mul(d, d), ordinary_scale), n, mul(b, transverse_scale)]
            common, (weights,) = integral_rows([[([1], q) for q in inputs]])
            cofactor = quotient(mul(mul(inputs[0], inputs[1]), inputs[2]), common)
            for q in [common, *weights, cofactor]:
                print(line([q]))
    if terminal:
        op = path.with_name(path.name.replace("_certificate", "_operator")).read_bytes()
        if hashlib.sha256(op).hexdigest() != op_hash:
            raise ValueError("unexpected differential operator")
        operator = json.loads(op)["coefficients"]
        if len(operator) != steps+1 or not operator[-1]:
            raise ValueError("unexpected differential order")
        terms = [(row, denominators[f"f{k}"]) for k, row in enumerate(operator)]
        for a, b in data["relation"][steps+1:]:
            terms.append((mul(operator[-1], a), mul(b, transverse_scale)))
        common, (weights,) = integral_rows([terms])
        for q in [common, *weights]:
            print(line([q]))
        for a, b in data["relation"]:
            print(line([a]))
            print(line([b]))


if __name__ == "__main__":
    path = (Path(__file__).resolve().parents[2] / "certificates" / "research" /
            "continuation_10_14" / "combinatorics10" / "orbit211_certificate.json")
    emit_forms(path, "cf54abaa228d1db2b52d49898402b3454100421ee3e960e9792be2b80e8892a1",
               "330a7603df234c46fd8efd296362fd616d8c512d8c2d6cf659d6c1dfb74a2e30",
               9, 6, [0, -12], [0, 0, 0, -54], sys.argv[1:])
