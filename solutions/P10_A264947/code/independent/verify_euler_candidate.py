"""A sufficient exact certificate for a proposed scalar A264947 recurrence.

    python verify_euler_candidate.py candidate.json.gz
    python verify_euler_candidate.py --self-test

For P=sum_j p_j(n) S^j form D=sum_j t^(r-j) p_j(theta-j), theta=t*d/dt.
If D is a rational differential left multiple of each of the four original
telescopers, Mellin integration of the exact differential identities proves
P annihilates those periods. The geometric component is tested separately.
A failed divisibility test is inconclusive about P acting on the particular
period sum. Only a complete five-component pass certifies the scalar relation.
"""

import argparse
import gzip
import json
import operator
from pathlib import Path

from flint import fmpz, fmpz_poly, nmod_poly

from desingularize_period import DATA, T, ZERO, primitive_euler


SOURCES = {"4": "recurrence10", "31": "spectral31", "22": "spectral22", "211": "combinatorics10"}


def read_recurrence(path):
    if path.suffix == ".npy":
        import numpy as np
        # Integer object arrays require pickle; use only trusted local input.
        values = np.load(path, allow_pickle=True)
        if values.ndim != 2 or not values.size:
            raise ValueError("expected a nonempty two-dimensional integer array")
        if any(isinstance(x, (bool, np.bool_)) for x in values.flat):
            raise ValueError("boolean coefficient")
        rows = [fmpz_poly([operator.index(x) for x in row]) for row in values]
    else:
        opener = gzip.open if path.suffix == ".gz" else open
        with opener(path, "rt", encoding="utf-8") as stream:
            data = json.load(stream, parse_int=fmpz)
        form = data.get("format")
        if isinstance(form, str) and form.startswith("A264947-type") and form.endswith("-balanced-euler-v1"):
            values, base = data["recurrence"], 16
        elif form == "A264947-operator-hex-v1":
            values, base = data["coefficients"], 16
        elif form is None:
            values, base = data["coefficients"], 10
        else:
            raise ValueError(f"unrecognized recurrence format: {form}")
        def coefficient(x):
            if isinstance(x, str):
                return fmpz(x) if base == 10 else int(x, 16)
            if isinstance(x, bool):
                raise ValueError("boolean coefficient")
            return operator.index(x)
        rows = [fmpz_poly([coefficient(x) for x in row]) for row in values]
    while rows and not rows[-1]:
        rows.pop()
    if not rows:
        raise ValueError("the proposed recurrence is zero")
    return rows


def inverse_mellin(rows):
    order = len(rows)-1
    degree = max(f.degree() for f in rows)
    coefficients = [[0]*(order+1) for _ in range(degree+1)]
    for j, f in enumerate(rows):
        for k, a in enumerate(f(T-j)):
            coefficients[k][order-j] = int(a)
    return [fmpz_poly(row) for row in coefficients]


def theta_left(rows, t):
    """Normal form of theta times an operator in left coefficient form."""
    zero = t*0
    return [t*f.derivative() + (rows[k-1] if k else zero)
            for k,f in enumerate(rows)] + [rows[-1]]


def theta_unstep(rows):
    """Recover L from the coefficients of theta L, in descending theta order."""
    col = rows[-1]
    result = [col]
    for k in range(len(rows)-2, 0, -1):
        col = rows[k] - T*col.derivative()
        result.append(col)
    return result[::-1]


def modular_failure(candidate, basis, p=65521):
    """Disprove right divisibility by one ordinary-point remainder if possible."""
    ring = lambda f: nmod_poly([int(a)%p for a in f], p)
    rows = [ring(f) for f in basis]
    if not rows[-1]:
        return None
    point = next((i for i in range(1,min(rows[-1].degree()+2, p)) if rows[-1](i)), None)
    if point is None:
        return None
    inv = pow(int(rows[-1](point)), -1, p)
    residual = [int(ring(f)(point)) for f in candidate]
    shifted_rows = []
    t = nmod_poly([0, 1], p)
    for h in range(max(0,len(candidate)-len(rows)+1)):
        shifted_rows.append([int(f(point)) for f in rows])
        if h < len(candidate)-len(basis):
            rows = theta_left(rows, t)
    for vals in reversed(shifted_rows):
        m = len(vals)-1
        scale = residual[m]*inv % p
        for i in range(m):
            residual[i] = (residual[i] - scale*vals[i]) % p
        residual.pop()
    return (p,point) if any(residual) else None


def exact_multiple(candidate, basis):
    """Fraction-free Euler right division, storing one shifted divisor at a time."""
    residual = list(candidate)
    shift = len(residual)-len(basis)
    if shift < 0:
        return False
    shifted = list(basis)
    for _ in range(shift):
        shifted = theta_left(shifted, T)
    for h in reversed(range(shift+1)):
        coefficient = residual.pop()
        if coefficient:
            common = basis[-1].gcd(coefficient)
            x, y = basis[-1]//common, coefficient//common
            residual = [x*v - y*f for v,f in zip(residual,shifted[:-1])]
            # Division by a common nonzero polynomial is permitted over Q(t).
            nonzero = [v for v in residual if v]
            if not nonzero:
                return True
            content = nonzero[0]
            for v in nonzero[1:]:
                content = content.gcd(v)
                if content.is_one():
                    break
            if not content.is_one():
                residual = [v//content for v in residual]
        if h:
            shifted = theta_unstep(shifted)
    return not any(residual)


def check(rows, labels):
    euler = inverse_mellin(rows)
    for label in labels:
        if label == "1111":
            if sum(((-3)**j*f for j,f in enumerate(rows)), ZERO):
                print("criterion failed for the geometric component")
                return False
        else:
            path = DATA / SOURCES[label] / f"orbit{label}_operator.json"
            base = primitive_euler(json.loads(path.read_text(encoding="utf-8"))["coefficients"])
            witness = modular_failure(euler, base)
            if witness:
                print(f"criterion failed for type {label}: ordinary-point remainder "
                      f"nonzero modulo {witness[0]} at t={witness[1]}")
                return False
            if not exact_multiple(euler, base):
                print(f"criterion failed for type {label} over Q(t)")
                return False
        print(f"PASS type {label} (exact)", flush=True)
    return True


def self_test():
    labels = ["4","31","22","211"]
    for label in labels:
        operators = list((DATA/SOURCES[label]).glob(f"orbit{label}_recurrence_order*.json"))
        if len(operators) != 1:
            raise ValueError(f"need one original type-{label} recurrence")
        rows = read_recurrence(operators[0])
        if not check(rows,[label]):
            raise ArithmeticError("original component recurrence failed")
    if not check([fmpz_poly([3]),fmpz_poly([1])], ["1111"]):
        raise ArithmeticError("geometric component failed")
    # Verify a full positive case and a detected perturbation for the
    # algebraic right-division procedure, without assuming a scalar candidate.
    base = [T+1,T*T-1]
    multiple = theta_left(theta_left(base,T),T)
    if not exact_multiple(multiple,base) or modular_failure(multiple,base):
        raise ArithmeticError("constructed product failed")
    multiple[0] += 1
    if exact_multiple(multiple,base) or not modular_failure(multiple,base):
        raise ArithmeticError("perturbation escaped")
    print("Component and perturbation tests passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("candidate",type=Path,nargs="?")
    group.add_argument("--self-test",action="store_true")
    labels = ["1111","4","22","211","31"]
    parser.add_argument("--component",choices=labels,help="perform only this component test")
    args=parser.parse_args()
    if args.self_test:
        self_test()
        return
    rows=read_recurrence(args.candidate)
    if not check(rows,[args.component] if args.component else labels):
        raise SystemExit(1)
    if args.component:
        print("Only the selected component was certified.")
    else:
        print(f"Certified A264947 recurrence for every n>=1: order {len(rows)-1}, "
              f"degree {max(f.degree() for f in rows)}.")


if __name__=="__main__":
    main()
