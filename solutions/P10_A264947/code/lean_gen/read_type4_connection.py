"""Decode the six archived elliptic connections into integer polynomial data.

Each output line gives a polynomial as coefficient,X-degree,y-degree,t-degree.
The first line is the discriminant. Each subsequent triple gives a common
denominator, the connection numerator, and the primitive numerator.
"""

import ast
import hashlib
import json
import math
from pathlib import Path


ZERO = {}
ONE = {(0, 0, 0): 1}
VARS = {name: {tuple(int(k == j) for k in range(3)): 1}
        for j, name in enumerate(("X", "y", "t"))}


def add(p, q):
    values = p.copy()
    for m, c in q.items():
        values[m] = values.get(m, 0) + c
    return {m: c for m, c in values.items() if c}


def scale(p, c):
    return {m: c*v for m, v in p.items() if c*v}


def mul(p, q):
    values = {}
    for (x, y, t), a in p.items():
        for (u, v, w), b in q.items():
            m = (x+u, y+v, t+w)
            values[m] = values.get(m, 0) + a*b
    return {m: c for m, c in values.items() if c}


def power(p, n):
    ans = ONE
    for _ in range(n):
        ans = mul(ans, p)
    return ans


def parse(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return scale(ONE, node.value), ONE
    if isinstance(node, ast.Name):
        return VARS[node.id], ONE
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        p, q = parse(node.operand)
        return scale(p, -1), q
    if not isinstance(node, ast.BinOp):
        raise ValueError(ast.dump(node))
    a, b = parse(node.left)
    if isinstance(node.op, ast.Pow):
        if not isinstance(node.right, ast.Constant) or not isinstance(node.right.value, int) or node.right.value < 0:
            raise ValueError("expected a natural number exponent")
        return power(a, node.right.value), power(b, node.right.value)
    c, d = parse(node.right)
    if isinstance(node.op, ast.Div):
        if not c:
            raise ZeroDivisionError
        return mul(a, d), mul(b, c)
    if isinstance(node.op, ast.Mult):
        return mul(a, c), mul(b, d)
    if isinstance(node.op, (ast.Add, ast.Sub)):
        sign = 1 if isinstance(node.op, ast.Add) else -1
        if b == d:
            return add(a, scale(c, sign)), b
        den, factors = common_multiple([b, d])
        return add(mul(a, factors[0]), scale(mul(c, factors[1]), sign)), den
    raise ValueError(ast.dump(node))


def exact_quotient(p, q):
    lead = max(q)
    result = {}
    while p:
        current = max(p)
        m = tuple(a-b for a, b in zip(current, lead))
        c, rem = divmod(p[current], q[lead])
        if min(m) < 0 or rem:
            return None
        result[m] = c
        p = add(p, mul({m: -c}, q))
    return result


def common_multiple(denominators):
    den = max(denominators, key=lambda q: max(map(sum, q)))
    common_content = math.lcm(*(math.gcd(*q.values()) for q in denominators))
    den = scale(den, common_content // math.gcd(*den.values()))
    factors = [exact_quotient(den, q) for q in denominators]
    if any(q is None for q in factors):
        den = ONE
        for q in denominators:
            den = mul(den, q)
        factors = [exact_quotient(den, q) for q in denominators]
    return den, factors


def emit(p):
    print(" ".join(",".join(map(str, (c, *m))) for m, c in sorted(p.items())))


def decode(expr):
    return parse(ast.parse(expr, mode="eval").body)


def main():
    path = (Path(__file__).resolve().parents[2] / "certificates" / "research" /
            "continuation_10_14" / "recurrence10" / "orbit4_connection.json")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != "cf2333274c1c0ba8f153219810e5ad52ff4251b80ebb338e794706ba6f555c13":
        raise ValueError("unexpected source archive for type 4")
    data = json.loads(raw)
    delta, den = decode(data["Delta"])
    if den != ONE:
        raise ValueError("nonintegral discriminant")
    emit(delta)

    for axis in ("y", "t"):
        for r in range(3):
            connection = [decode(e) for e in data["connections"][axis][r]]
            primitive = decode(data["certificates"][axis][r])
            entries = connection + [primitive]
            # The input denominators are integer multiples of a common polynomial,
            # sometimes with an extra t. Every exact division below is checked.
            den, multiples = common_multiple([q for _, q in entries])
            if any(q is None for q in multiples) or any(m[0] for m in den):
                raise ValueError("denominators must admit a common X-independent multiple")
            row = ZERO
            for j, ((p, _), q) in enumerate(zip(connection, multiples)):
                row = add(row, mul(power(VARS["X"], j), mul(p, q)))
            emit(den)
            emit(row)
            emit(mul(primitive[0], multiples[-1]))


if __name__ == "__main__":
    main()
