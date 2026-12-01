"""Prove an existence upper bound for an integral common multiple in a given box.

Run python bound_integer_box.py 1000 500, or omit both arguments for examples.
Only integer arithmetic on the published operator coefficients is used.
"""

import argparse
import json
from math import gcd, prod

from flint import fmpz_poly
from verify661_local import EXPECTED, SPEC, load_components, verify_component


def low_degree_multiple(label, source, component):
    """Convert the archived differential coefficients and prove right divisibility."""
    file = SPEC.parents[1] / source / f"orbit{label}_operator.json"
    polys = json.loads(file.read_text(encoding="utf-8"))["coefficients"]
    items = [(k, m, int(a)) for k, poly in enumerate(polys)
             for m, a in enumerate(poly) if a]
    left = min(k-m for k, m, _ in items)
    right = max(k-m for k, m, _ in items)
    n, one = fmpz_poly([0, 1]), fmpz_poly([1])
    rows = [fmpz_poly([]) for _ in range(right-left+1)]
    for k, m, a in items:
        j = k-m-left
        rows[j] += a * prod((n+j-h for h in range(k)), start=one)
    content = gcd(*(int(p.content()) for p in rows))
    rows = [p // content for p in rows]
    verify_component(rows, component, EXPECTED[label][2])
    return rows


def operators(low_degree):
    components = load_components()
    if low_degree:
        for label, source in (("4", "recurrence10"), ("22", "spectral22")):
            components[label] = low_degree_multiple(label, source, components[label])
    inputs = {label: [list(map(int, p)) for p in rows] for label, rows in components.items()}
    if set(inputs) != {"4", "22", "31", "211", "1111"}:
        raise ValueError("unexpected component set")
    if inputs.pop("1111") != [[3], [1]]:
        raise ValueError("expected L1111 = S + 3")
    # Right division by S+3 gives the remainder sum_j (-3)^j b_j(n).
    terms = inputs["211"]
    remainder = [0] * max(map(len, terms))
    for j, polynomial in enumerate(terms):
        for u, a in enumerate(polynomial):
            remainder[u] += (-3)**j * a
    if any(remainder):
        raise ValueError("L211 does not have S+3 as a right factor")
    for label, terms in inputs.items():
        if gcd(*(a for polynomial in terms for a in polynomial)) != 1:
            raise ValueError(f"nonprimitive component {label}")
    return inputs


def bounds(inputs, order, degree):
    ncoords = (order+1) * (degree+1)
    unknowns = 0
    height_sum = 0
    component_bits = {}
    for label, terms in inputs.items():
        s, d = len(terms)-1, max(map(len, terms))-1
        if order < s or degree < d:
            raise ValueError(f"box is too small for polynomial multiples of {label}")
        # Y = Q_i L_i. For each output coordinate the relevant shifts in
        # L_i(n+j) satisfy 0 <= j <= order-s. The row 1-norm of the
        # coefficient map Q_i -> Y is at most this K_i by the binomial theorem.
        scale = order-s+1
        k_i = sum(abs(a) * scale**u for polynomial in terms
                  for u, a in enumerate(polynomial))
        h_i = component_bits[label] = k_i.bit_length()
        u_i = (order-s+1) * (degree-d+1)
        unknowns += u_i
        height_sum += u_i * h_i

    equations = (len(inputs)-1) * ncoords
    surplus = unknowns-equations
    if surplus <= 0:
        raise ValueError("the dimension count gives no upper bound in this box")
    # Let each coefficient of Q_i run from 0 to 2^(B-h_i)-1. The number
    # of tuples is 2^(unknowns*B-height_sum). Each product has entries
    # of absolute value <2^B. The three differences Q_i L_i - Q_4 L_4
    # have fewer than 2^(equations*(B+2)) possible lists. A collision
    # gives a nonzero common product by injectivity of right multiplication.
    b = max((height_sum+2*equations)//surplus+1, max(component_bits.values())+1)
    if unknowns*b-height_sum <= equations*(b+2):
        raise ArithmeticError("pigeonhole inequality failed")
    # The difference of two Q_i tuples obeys the same absolute bounds.
    # For primitive L_i, content(Q_i L_i)=content(Q_i): the reduction of
    # the product of two primitive operators is nonzero in every F_p[n][S].
    # Thus normalizing the common product preserves all integer quotients.
    return ncoords, surplus, b, b-component_bits["31"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("box", type=int, nargs="*", metavar="INT",
                        help="upper bounds on order and degree")
    parser.add_argument("--original", action="store_true",
                        help="use the original type-4 and type-22 right factors")
    args = parser.parse_args()
    if len(args.box) not in (0, 2):
        parser.error("specify both order and degree, or neither")
    boxes = [args.box] if args.box else [(2250, 192), (2500, 220), (4500, 480)]
    inputs = operators(not args.original)
    for order, degree in boxes:
        try:
            ncoords, surplus, y_bits, x_bits = bounds(inputs, order, degree)
        except ValueError as error:
            parser.error(str(error))
        print(f"order<={order} degree<={degree} Y_coordinates={ncoords} "
              f"dimension_lower_bound={surplus} exists_Y_bits<={y_bits} "
              f"same_operator_X31_bits<={x_bits}")


if __name__ == "__main__":
    main()
