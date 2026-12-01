"""Read the quartics Dtilde and h_Dtilde_basis from the type-211 archive.

Output the coefficients of X^0 through X^4 for D and the numerator of H,
followed by the X-independent denominator of H, and then numerator and
denominator rows for J, disc(p*), b1 and br. Terms are integer,z-degree,r-degree.
"""

import ast
import hashlib
import json
from pathlib import Path


def add(left, right):
    result = left.copy()
    for powers, value in right.items():
        result[powers] = result.get(powers, 0) + value
    return {powers: value for powers, value in result.items() if value}


def multiply(left, right):
    result = {}
    for powers, coefficient in left.items():
        for other, factor in right.items():
            index = tuple(a + b for a, b in zip(powers, other))
            result[index] = result.get(index, 0) + coefficient * factor
    return {index: value for index, value in result.items() if value}


def polynomial(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return {(0, 0, 0): node.value} if node.value else {}
    if isinstance(node, ast.Name):
        names = ("X", "z", "r")
        return {tuple(int(i == names.index(node.id)) for i in range(3)): 1}
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return {index: -value for index, value in polynomial(node.operand).items()}
    if not isinstance(node, ast.BinOp):
        raise ValueError(ast.dump(node))
    lhs = polynomial(node.left)
    if isinstance(node.op, ast.Pow):
        if not isinstance(node.right, ast.Constant) or type(node.right.value) is not int or node.right.value < 0:
            raise ValueError("expected a nonnegative integer exponent")
        result = {(0, 0, 0): 1}
        for _ in range(node.right.value):
            result = multiply(result, lhs)
        return result
    rhs = polynomial(node.right)
    if isinstance(node.op, ast.Add):
        return add(lhs, rhs)
    if isinstance(node.op, ast.Sub):
        return add(lhs, {index: -value for index, value in rhs.items()})
    if isinstance(node.op, ast.Mult):
        return multiply(lhs, rhs)
    raise ValueError(ast.dump(node))


def emit_rows(poly, degree):
    if max((m[0] for m in poly), default=0) != degree:
        raise ValueError(f"expected exact X degree {degree}")
    for i in range(degree + 1):
        print(" ".join(f"{v},{z},{r}" for (x, z, r), v in sorted(poly.items()) if x == i) or "0,0,0")


def main():
    archive = (Path(__file__).resolve().parents[2] / "certificates/research/continuation_10_14"
               / "combinatorics10/orbit211_setup.json")
    raw = archive.read_bytes()
    if hashlib.sha256(raw).hexdigest() != "ab2dd40d327c6d3acb19a5bbde6b39da2aeb6d2fdffa52b7fb6987d525c19bee":
        raise ValueError("unexpected type-211 chart archive")
    data = json.loads(raw)
    quotient = ast.parse(data["h_Dtilde_basis"], mode="eval").body
    if not isinstance(quotient, ast.BinOp) or not isinstance(quotient.op, ast.Div):
        raise ValueError("expected the chart amplitude as a single quotient")
    emit_rows(polynomial(ast.parse(data["Dtilde"], mode="eval").body), 4)
    emit_rows(polynomial(quotient.left), 4)
    emit_rows(polynomial(quotient.right), 0)
    for key, degree in (("jacobian_J", 0), ("spectral_discriminant", 0), ("b1", 1), ("br", 1)):
        fraction = ast.parse(data[key], mode="eval").body
        if not isinstance(fraction, ast.BinOp) or not isinstance(fraction.op, ast.Div):
            raise ValueError(f"expected quotient for {key}")
        emit_rows(polynomial(fraction.left), degree)
        emit_rows(polynomial(fraction.right), 0)


if __name__ == "__main__":
    main()
