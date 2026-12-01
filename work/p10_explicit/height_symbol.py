"""Height bounds for polynomial common left multiples of the five input operators.

For any rational multiplier the leading symbol at n=infinity multiplies as an
ordinary polynomial in the shift variable z. Indeed, shifts n -> n+j preserve
the leading Laurent coefficient at infinity, and Q[z] is an integral domain.
Consequently the primitive LCM of the five component symbols divides the top
n-degree symbol of every common left multiple in Z[n][S], also over Z[z] by
Gauss's lemma. Its nonzero constant divides the first nonzero coefficient of
that symbol. A second Graeffe computation counts the roots inside the unit
circle. Evaluating the Mahler measure at a smaller radius then gives a
coefficient-height bound independent of the order.

The second computation specializes to the coordinate profile of the observed
canonical row. If this restricted homogeneous system has nullity one over Q,
signed maximal minors of independent rows give an integral generator. We
bound their size by Hadamard using coefficient 1-norms during fixed-step
right pseudo-reduction of individual monomials. This upper bound is conditional
on the rational line existing; it does not reconstruct a common multiple.
"""

from math import comb, isqrt

from flint import fmpz_poly

from core import COMPS


def primitive_symbol(terms):
    degree = max(map(len, terms)) - 1
    top = fmpz_poly([row[degree] if len(row) > degree else 0 for row in terms])
    result = top // top.content()
    return result if result.leading_coefficient() > 0 else -result


def shifted_norm_bound(poly, shift):
    # ||p(n+t)||_1 <= sum_i |p_i|(1+|t|)^i, by the binomial theorem.
    value = 0
    for coefficient in reversed(poly):
        value = value * (1 + abs(shift)) + abs(coefficient)
    return value


def residual_height_exponent(terms, target_order):
    order = len(terms) - 1
    exponent = 0
    for shift in range(target_order - order + 1):
        norms = [shifted_norm_bound(poly, shift) for poly in terms]
        # A new coordinate is a sum of at most two products with old ones.
        factor = norms[-1] + max(norms[:-1])
        exponent += (factor - 1).bit_length()
    return exponent


def graeffe(symbol, rounds):
    """Square all roots at every iteration, preserving their multiplicities."""
    z = fmpz_poly([0, 1])
    result = symbol
    for _ in range(rounds):
        cs = result.coeffs()
        even = fmpz_poly(cs[::2])
        odd = fmpz_poly(cs[1::2])
        result = even * even - z * odd * odd
    return result


def mahler_witness(symbol, rounds):
    """Return (index, b) certifying M(symbol) > 2^b with integer arithmetic.

    E(z)^2 - z O(z)^2 for F(z)=E(z^2)+z O(z^2) squares the roots
    and squares its Mahler measure. Each degree-d polynomial has
    |[z^j]F| <= binomial(d,j) M(F), by the elementary symmetric sum.
    """
    f = graeffe(symbol, rounds)
    d = f.degree()
    candidates = [(((abs(int(a)) - 1) // comb(d, j)).bit_length() - 1, j)
                  for j, a in enumerate(f) if a]
    logbound, j = max(candidates)
    b = logbound // (2**rounds)
    if not abs(int(f[j])) > comb(d, j) * (1 << (b * 2**rounds)):
        raise ArithmeticError("invalid Mahler measure witness")
    return j, b


def main():
    common = fmpz_poly([1])
    for _, terms in COMPS:
        symbol = primitive_symbol(terms)
        common = (common // common.gcd(symbol)) * symbol
    common = common // common.content()
    if common.leading_coefficient() < 0:
        common = -common
    constant = abs(int(common[0]))
    if not constant:
        raise ValueError("the common symbol has zero constant coefficient")
    print(f"primitive symbol LCM degree: {common.degree()}")
    print(f"absolute constant coefficient: {constant} ({constant.bit_length()} bits)")
    print(f"leading coefficient: {common.leading_coefficient()} "
          f"({int(common.leading_coefficient()).bit_length()} bits)")

    rounds = 7
    j, b = mahler_witness(common, rounds)
    # M(P) <= ||P||_2 (Jensen and Parseval), <= sqrt(r+1) H.
    # Integral quotients have M >= 1, so M(P) >= M(common).
    print(f"Graeffe rounds={rounds}, witness coefficient={j}, "
          f"Mahler measure > 2^{b}")
    print(f"Thus orders <= 662 (sqrt(663)<32) need at least {b - 5 + 1} bits.")

    z = fmpz_poly([0, 1])
    remaining, remainder = divmod(common, (z+1)*(z-1)**5)
    if remainder:
        raise ArithmeticError("unexpected factors on the unit circle")
    split = graeffe(remaining, 5)
    inside = 84
    if 2*abs(split[inside]) <= sum(abs(c) for c in split):
        raise ArithmeticError("missing strict Rouche dominance")
    # The single monomial z^84 dominates on |z|=1. Squaring roots and
    # removing the six unit-circle roots preserve the count inside.
    # For T=FQ, remove powers of z so that |Q(0)| >= 1. At radius u<1,
    # M(T(uz)) >= M(F(uz)) >= u^inside M(F), while Parseval gives
    # M(T(uz)) <= H(T)/sqrt(1-u^2). Choose u^2=inside/(inside+1).
    loss = 4
    if (1 << (2*loss))*inside**inside <= (inside+1)**(inside+1):
        raise ArithmeticError("scaled-radius bound too weak")
    print(f"Graeffe unit-disk witness: {inside} roots inside, "
          "after removing (z+1)(z-1)^5 and five root squarings")
    print(f"Every order requires H > 2^{b-loss}, "
          f"at least {b-loss+1} coefficient bits.")

    order, degree, top_degree = 661, 62, 34
    unknowns = order * (degree + 1) + top_degree + 1
    rank = unknowns - 1
    exponents = [(name, residual_height_exponent(terms, order)) for name, terms in COMPS]
    print("residual matrix entry exponents by component:", exponents)
    row_factor = isqrt(rank - 1) + 1
    row_norm_exponent = max(b for _, b in exponents) + (row_factor - 1).bit_length()
    print(f"conditional bound (rational nullity one, {unknowns} coordinates): "
          f"max |primitive coefficient| <= 2^{rank * row_norm_exponent}")


if __name__ == "__main__":
    main()
