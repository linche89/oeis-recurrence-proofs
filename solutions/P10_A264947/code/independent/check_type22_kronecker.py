"""Verify the type-22 Euler right multiple from the two small operators.

At t=2^bits, track the exact GMP integer and a bound on the sum of absolute
coefficients of each residual polynomial. The optional time budget is tested
between Ore rows. It never turns an incomplete run into a passing check.
"""
import argparse
import json
from pathlib import Path
import time


def height(row):
    return sum(map(abs, row))


def euler_base(ordinary):
    """Convert t² sum p_k(t) D^k using t^k D^k = (theta)_k."""
    terms = [(i + 2 - k, k, c) for k, row in enumerate(ordinary)
             for i, c in enumerate(row) if c]
    if min(e for e, _, _ in terms) < 0:
        raise ValueError("the t² normalization leaves a negative exponent")
    width = max(e for e, _, _ in terms) + 1
    base = [[0] * width for _ in ordinary]
    falling = [1]
    for k, row in enumerate(ordinary):
        if k:
            prev = falling
            falling = [0] * (k + 1)
            for j, c in enumerate(prev):
                falling[j] -= (k - 1) * c
                falling[j + 1] += c
        for i, c in enumerate(row):
            if c:
                for j, v in enumerate(falling):
                    base[j][i + 2 - k] += c * v
    for row in base:
        while row and row[-1] == 0:
            row.pop()
    return base


def theta_step(operator):
    rows = []
    for k in range(len(operator) + 1):
        same = operator[k] if k < len(operator) else []
        left = operator[k-1] if k > 0 else []
        rows.append([(j*same[j] if j < len(same) else 0) + (left[j] if j < len(left) else 0)
                     for j in range(max(len(same), len(left)))])
    return rows


def pack(row, bits, integer):
    value = integer(0)
    for c in reversed(row):
        value = (value << bits) + c
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time-limit", type=float, default=120.0)
    args = parser.parse_args()
    from flint import fmpz
    path = (Path(__file__).resolve().parents[2] / "certificates/research/continuation_10_14/spectral22")
    base = euler_base(json.loads((path/"orbit22_operator.json").read_bytes())["coefficients"])
    target = json.loads((path/"orbit22_small_54_12.json").read_bytes())["coefficients"]
    frames = [base]
    derivative_count = len(target)-len(base)+1
    for _ in range(derivative_count - 1):
        frames.append(theta_step(frames[-1]))
    lc = base[-1]
    bound = list(map(height, target))
    for frame in reversed(frames):
        bound = [height(lc)*s + bound[-1]*height(a) for s, a in zip(bound[:-1], frame[:-1])]
    bits = max(b.bit_length() for b in bound)
    print(f"{bits=}, final height bits {[b.bit_length() for b in bound]}", flush=True)
    start = time.monotonic()
    digit = pack(lc, bits, fmpz)
    residual = [pack(q, bits, fmpz) for q in target]
    for j in reversed(range(derivative_count)):
        frame = frames[j]
        if frame[-1] != lc or len(frame) != len(residual):
            raise ValueError("unaligned Ore leading coefficient")
        pivot = residual[-1]
        residual = [digit*r - pivot*pack(a,bits,fmpz) for r, a in zip(residual[:-1],frame[:-1])]
        elapsed = time.monotonic()-start
        print(f"j={j} residual length={len(residual)}, seconds={elapsed:.2f}", flush=True)
        if elapsed > args.time_limit:
            raise SystemExit("time limit reached before a complete certificate")
    if len(residual) != len(base)-1 or any(residual):
        raise SystemExit("nonzero pseudo-remainder")
    print("PASS: zero integer pseudo-remainder with certified coefficient bound",flush=True)


if __name__ == "__main__":
    main()
