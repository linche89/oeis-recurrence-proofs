"""Separate the actual 22 and 211 residuals of the two modular candidates.

The window n=4,...,11 only uses total counts through n=63.  The first seven
22-periods independently rule out individual annihilation, even after
transferring a shared order-four solution between the two components.
"""

import json
from fractions import Fraction

import numpy as np
from flint import nmod_mat

from probe_period_residual import (
    DATA, HERE, compact_pair, compact_window, euler_pair, fundamental, image,
    integer_prolongation, standard_values,
)
from verify_component_values import component_values


START = 4
LENGTH = 64


def other_components(p):
    old = {row["label"]: row["coefficients"] for row in json.loads(
        (DATA/"global10"/"recurrence_spec.json").read_text())["components"]}
    blocks = [fundamental(standard_values(old[label], START, LENGTH-len(old[label])+1, p), p)
              for label in ("4", "1111")]
    a, _ = euler_pair("31", p)
    first, _ = integer_prolongation("31")
    blocks.append(compact_window(a, [[list(map(int, row)) for row in first]], START, LENGTH, p, 20))
    return np.column_stack(blocks)


def separating_value(basis, values, p):
    null, d = nmod_mat(basis.T.tolist(), p).nullspace()
    if d != 1:
        raise ArithmeticError("the short window should have codimension one")
    line = [int(v[0]) for v in null.tolist()]
    scale = pow(line[-1], -1, p)
    return sum(a*scale*b for a,b in zip(line, values)) % p


def check(p, values22, counts):
    pair = compact_pair(p, START, LENGTH)
    other = other_components(p)
    c = json.loads((DATA/"combinatorics10"/"common_22_211_order4.json").read_text())["coefficients"]
    shared = fundamental(standard_values(c, START, LENGTH-4, p), p)
    total = np.array([[counts[START+i] % p] for i in range(LENGTH)], dtype=np.int64)
    values = [v.numerator * pow(v.denominator, -1, p) % p for v in values22]
    for r in (41, 52):
        with np.load(HERE/f"actual_candidate_r{r}_p{p}.npz", allow_pickle=False) as data:
            if int(data["prime"]) != p or len(data["coefficients"]) != r+1:
                raise ArithmeticError("incorrect candidate archive")
            op = data["coefficients"]
        if np.any(image(p, START, total, op)[:8]) or np.any(image(p, START, other, op)[:8]):
            raise ArithmeticError("extra residual in the total or other components")
        z = image(p, START, pair, op)[:8]
        rank = lambda a: nmod_mat(a.tolist(), p).rank()
        if [rank(z[:, :12]), rank(z[:, 12:]), rank(z), rank(image(p, START, shared, op)[:8])] != [8,8,8,2]:
            raise ArithmeticError("unexpected residual or shared-mode rank")
        kernel, d = nmod_mat(z[:, :12].tolist(), p).nullspace()
        if d != 4:
            raise ArithmeticError("unexpected dimension of 22-kernel")
        # The type-22 fundamental columns have the identity in the first 12 rows.
        if not np.array_equal(pair[:12, :12], np.eye(12, dtype=np.int64)):
            raise ArithmeticError("the 22 coordinates are not its actual initial terms")
        basis = np.array(kernel.tolist(), dtype=np.int64)[:, :d]
        solo = separating_value(basis[:5], values, p)
        moved = separating_value(np.column_stack((basis[:7], shared[:7])), values, p)
        if not solo or not moved:
            raise ArithmeticError("the actual 22 periods are not separated")
        print(f"p={p} order={r} residual ranks 8/8/8; actual 22 obstruction "
              f"{solo}, modulo all shared modes {moved}; actual 211 residual cancels it.")


if __name__ == "__main__":
    actual22 = [component_values(n)[2] for n in range(START, START+7)]
    expected = [Fraction(x) for x in ("834327/32", "6341625/8", "200774367/8",
                "6532637193/8", "868332314025/32", "917444281005", "31475695521780")]
    if actual22 != expected:
        raise ArithmeticError("independent period prefix changed")
    count_file = DATA.parents[1]/"independent_a264947_n1_80_exact.txt"
    direct = {int(n): int(v) for n, v in (line.split() for line in count_file.read_text().splitlines())}
    for prime in (998244353, 1000000007):
        check(prime, actual22, direct)
