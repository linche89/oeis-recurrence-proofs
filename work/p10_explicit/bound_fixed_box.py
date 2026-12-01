"""Conditional Siegel upper bound in the original order 662, degree 62 box.

Run python bound_fixed_box.py. The hypothesis is that the rational common
multiple space in this box has dimension at least 59. The program computes
integer row-norm bounds without materializing its coefficient matrix.

Write z=n+j at multiplier shift j. The endpoint lemma in verify661_local
bounds the two possible denominators of q_j by A(z) and A(z+1). For A=1,
use free polynomials p_j(z). Otherwise split into polynomial and proper
fractions. At the interior pole A(n+t), only shifts t-1 and t contribute.
In the variable z=n+t let u=-b_{s-1}(z), v=b_s(z-1). Cancellation at shift
t+s-1 forces the residue pair to be theta(z)*(u,v) modulo A since v is a
unit there. All these pairs are allowed by the checked polynomial divisions
below. Endpoint single residues vanish since the b_h have gcd one. Coprime
A-translates in any one output coefficient permit these pole comparisons.

Use one theta_t of degree < deg A at each t=1,...,r-s, lifting both residues
with the *unreduced* theta_t*(u,v). Compensate their polynomial parts with
p_j(n+j), of degree <= max(D-d, deg u-1, deg v-1). The representation by
these multiplier coefficients is injective, by the residues and then the
Ore domain property. Write each output in the variable z=n+ell. Its row
at ell receives p_{ell-h}(z-h)b_h(z-h) and theta_{ell-h}(z-h)g_h(z-h).
Equating the four products to the type-4 product gives an integer matrix.
That product already has degree <= D. Type 211 implies type 1111 by the
right factor S+3, checked below. Thus the rational kernel is the required
space; the product with any fixed component is uniquely determined.
"""

from verify661_local import ONE, X, ZERO, endpoint_factor, load_components


R, D = 662, 62


def ceil_log2(n):
    return (n - 1).bit_length()


def component_block(rows):
    s = len(rows) - 1
    m = R - s
    d = max(b.degree() for b in rows)
    a = endpoint_factor(rows, m, X, None)
    deg_a = a.degree()
    p_degree = D - d
    entries = [(h, b) for h, b in enumerate(rows)]
    local = []
    if deg_a:
        content_poly = rows[0]
        for b in rows[1:]:
            content_poly = content_poly.gcd(b)
        if content_poly.degree() or any(a.gcd(a(X+h)).degree() for h in range(1, s+2)):
            raise ValueError("unexpected polynomial content or pole collision")
        u, v = -rows[s-1], rows[s](X-1)
        if a.gcd(v).degree():
            raise ValueError("pivot residue is not invertible")
        for h in range(-1, s+1):
            left = rows[h+1](X-1) if h < s else ZERO
            right = rows[h] if h >= 0 else ZERO
            g, rem = divmod(u*left + v*right, a)
            if rem:
                raise ValueError("adjacent residue fails to cancel")
            local.append((h, g))
        p_degree = max(p_degree, u.degree()-1, v.degree()-1)

    cols = (m+1)*(p_degree+1) + m*deg_a
    degree = max(p_degree+d, max((g.degree()+deg_a-1 for _,g in local), default=-1))
    # Every coefficient row has l2 norm <= l1 norm <= this integer.
    bound = 0
    for block, cap in ((entries, p_degree), (local, deg_a-1)):
        for h, poly in block:
            shifted_l1 = sum(abs(int(c)) for c in poly(X-h))
            bound += shifted_l1 * sum((1+abs(h))**e for e in range(cap+1))
    return cols, degree, bound


def main():
    operators = load_components()
    if (operators["1111"] != [3*ONE, ONE] or
            sum(((-3)**j*b for j,b in enumerate(operators["211"])), ZERO)):
        raise ArithmeticError("right factor S+3 missing")
    blocks = {i: component_block(operators[i]) for i in ("4", "22", "31", "211")}
    _, anchor_degree, anchor_bound = blocks["4"]
    if anchor_degree != D:
        raise ArithmeticError("need additional degree-cut equations")
    nullity_lower = 59
    unknowns = sum(cols for cols, _, _ in blocks.values())
    rank_left = unknowns-nullity_lower
    comparisons = []
    for i, (cols, degree, bound) in blocks.items():
        print(f"type {i}: unknowns={cols}, product_degree_bound={degree}")
        if i != "4":
            row_count = (R+1)*(max(degree,anchor_degree)+1)
            comparisons.append((ceil_log2(bound+anchor_bound), row_count))
    # Independent rows for Bombieri-Vaaler have Gram volume bounded by
    # the product of their Euclidean norms. Taking the largest exponents
    # is safe, and the gcd of the maximal minors is at least one.
    total = 0
    for exponent, available in sorted(comparisons, reverse=True):
        count = min(available, rank_left)
        total += count * exponent
        rank_left -= count
    if rank_left:
        raise ArithmeticError("row count below declared rank bound")
    h_parameters = total // nullity_lower + 1
    xcap = D-max(b.degree() for b in operators["31"])
    shift_x = (xcap+1)*(R-len(operators["31"])+2)**xcap
    shift_y = (D+1)*(R+1)**D
    print(f"Conditional on rational nullity >= {nullity_lower}:")
    print(f"unknowns={unknowns}, parameter_bits<={h_parameters}, "
          f"X_bits<={h_parameters+ceil_log2(shift_x)}, "
          f"Y_bits<={h_parameters+ceil_log2(anchor_bound*shift_y)}")


if __name__ == "__main__":
    main()
