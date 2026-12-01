"""Clear the rational parameter coefficients in the original type-22 Hermite archive."""
import hashlib
import json
import sys
from pathlib import Path

from read_type211_forms import integral_rows, line, mul, quotient

def main():
    path = (Path(__file__).resolve().parents[2] / "certificates" / "research" /
            "continuation_10_14" / "spectral22" / "orbit22_certificate.json")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != "c9ba83bed0d3916faba653627dc39399b7e0b2d59af8b75bb74efc4d57821a72":
        raise ValueError("unexpected type-22 Hermite archive")
    data = json.loads(raw)
    names = ["binit", "f0", *(v for k in range(6) for v in (f"b{k}", f"f{k+1}"))]
    if [f["name"] for f in data["forms"]] != names or len(data["relation"]) != 13:
        raise ValueError("unexpected type-22 Hermite certificate shape")
    forms = {f["name"]: f for f in data["forms"]}
    denominators = {}
    terminal = "--terminal" in sys.argv
    for name in (n for n in sys.argv[1:] if not n.startswith("--")):
        f = forms[name]
        if len(f["numerator"]) != 3 or f["G_power"] != (2 if name == "binit" else 1):
            raise ValueError("unexpected elliptic basis or pole order")
        denominator, rows = integral_rows(f["numerator"])
        denominators[name] = denominator
        if not terminal:
            print(line([denominator]))
            for row in rows:
                print(line([[c*9**f["G_power"] for c in poly] for poly in row]))
    if "--weights" in sys.argv:
        for k in range(6):
            d = denominators[f"f{k}"]
            n = denominators[f"f{k+1}"]
            b = denominators[f"b{k}"]
            inputs = [mul(mul(d, d), [4]), n, mul(b, [2])]
            common, (weights,) = integral_rows([[([1], q) for q in inputs]])
            cofactor = quotient(mul(mul(inputs[0], inputs[1]), inputs[2]), common)
            for q in [common, *weights, cofactor]:
                print(line([q]))
    if terminal:
        op = path.with_name("orbit22_operator.json").read_bytes()
        if hashlib.sha256(op).hexdigest() != "ef516b51a472eebb8b813aa42df0ca222a4ccdbace751ed32e1ee4c860c7fa24":
            raise ValueError("unexpected type-22 differential operator")
        operator = json.loads(op)["coefficients"]
        if len(operator) != 7 or not operator[-1]:
            raise ValueError("expected the order-six operator")
        terms = [(row, denominators[f"f{k}"]) for k, row in enumerate(operator)]
        for a, b in data["relation"][7:]:
            terms.append((mul(operator[-1], a), mul(b, [2])))
        common, (weights,) = integral_rows([terms])
        for q in [common, *weights]:
            print(line([q]))
        for a, b in data["relation"]:
            print(line([a]))
            print(line([b]))


if __name__ == "__main__":
    main()
