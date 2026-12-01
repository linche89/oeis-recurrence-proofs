"""Check the head of an integer recurrence valid for n >= 1.

Run python check_head_roots.py Y.json.gz on an expanded integer operator, or
pass a trusted local Y.npy. Both are indexed by ascending shift and ascending
power. The output gives sufficient initial
data for unique forward propagation, assuming the recurrence has been proved.
"""

import argparse
import operator

import numpy as np
from flint import fmpz_poly, nmod_poly
from quotient31 import load_operator


def order_and_head(rows):
    if not isinstance(rows, np.ndarray) or rows.ndim != 2 or min(rows.shape) < 1:
        raise ValueError("expected a nonempty rectangular shift-by-power array")
    if rows.shape[0] < 2:
        raise ValueError("expected a recurrence of positive order")
    for coefficient in rows.flat:
        if isinstance(coefficient, (bool, np.bool_)):
            raise ValueError("boolean coefficient")
        operator.index(coefficient)
    head = fmpz_poly([operator.index(c) for c in rows[-1]])
    if not head:
        raise ValueError("last shift is zero; supply the actual order of the operator")
    return rows.shape[0] - 1, head


def positive_integer_roots(head):
    primitive = head // head.content()
    coefficients = list(map(int, primitive))
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        reduction = nmod_poly(coefficients, p)
        if all(reduction(a) for a in range(p)):
            return [], f"nonzero on every residue modulo {p}"
    # roots() on fmpz_poly finds all roots in Z, including multiplicities.
    roots = sorted((int(root), int(m)) for root, m in primitive.roots() if root >= 1)
    return roots, "exact integer roots of the primitive head polynomial"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", help="expanded Y.json.gz or trusted local Y.npy")
    args = parser.parse_args()
    order, head = order_and_head(load_operator(args.candidate))
    roots, method = positive_integer_roots(head)
    print(f"order={order} head_degree={head.degree()} domain=n>=1")
    print(f"root check: {method}")
    print("positive integer roots (n, multiplicity):", roots)
    print(f"initial indices for forward propagation: 1..{order}")
    print("additional indices for forward propagation:", [n + order for n, _ in roots])


if __name__ == "__main__":
    main()
