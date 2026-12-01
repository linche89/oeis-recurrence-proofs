# Independent audit of the finite Gram recurrence construction

Date: 2026-11-28.

## Scope and conclusion

The audit concerns the algebraic construction in `proof.md`, starting from
already proved component recurrences. It does not replace the individual
spectral certificates or the Mellin/trace proof connecting their sum to
A264947. The construction is valid, including its rank-deficient Gram
case and its treatment of zeros of component leading coefficients.

## Points checked

1. **The cleared state identity is valid at every index.** The block matrix
   uses products of the other leading coefficients; no evaluation divides
   by a polynomial that could vanish. Iterating `A(n)u_n=D(n)u_(n+1)` and
   multiplying the remaining scalar factors gives every row of the stated
   `W(n)u_n=B(n)(a_n,...,a_(n+R))` identity for every integer `n>=1`.

2. **The row order and shifts agree.** Over `Q(n)`, `W_j=B H_j`, where
   `H_(j+1)(n)=H_j(n+1) C(n)`. At the first row dependence, shift every
   rational coefficient and then right-multiply by `C(n)`. All later rows
   remain in the same span. No inverse of `C(n)` is used. Consequently the
   first `R` rows and all `R+1` rows have the same rational-function rank.

3. **The Gram matrix has the required kernel.** The field `Q(n)` is formally
   real: a sum of rational-function squares that is identically zero has
   every summand zero. Thus `ker(W W^T)=ker(W^T)` and both Gram and `W` have
   rank `q`. Cauchy–Binet expresses the relevant characteristic coefficients
   as sums of squares of minors; their lowest nonzero epsilon exponent is
   exactly `nu=R+1-q`.

4. **The chosen adjugate coefficient is a relation.** Every `R`-by-`R`
   cofactor contains at least `R-q=nu-1` epsilon factors in each potentially
   nonzero determinant term. In the adjugate identity, the coefficient at
   epsilon power `nu-1` therefore gives `G p=0`, hence `W^T p=0`.

5. **The last coefficient is nonzero.** Its principal cofactor is the Gram
   characteristic polynomial of the first `R` rows. Those rows have rank
   `q` by point 2, so the selected coefficient is a nonzero sum of squares
   of `q`-by-`q` minors. This checks the crucial last-coordinate condition;
   an arbitrary nonzero kernel vector would not suffice.

6. **No exceptional-index cancellation is hidden.** The final coefficients
   are `P_j=B p_j`, with `B` retained. Hence the recurrence holds even at
   zeros of `B`. Since `B` and `p_R` are nonzero polynomials, `P_R` is also
   a nonzero polynomial. The asserted order is an upper bound for a
   concrete nonzero recurrence, not a minimal-order claim.

7. **The degree bounds are sufficient.** Each entry of `A` has degree at
   most `d=sum_i d_i`, and each entry of `W` degree at most `Rd`. Therefore
   each entry of `G` has degree at most `2Rd`. Every adjugate entry has
   `n` degree at most `2R^2 d`; multiplying by `B` adds at most `Rd`, giving
   `(2R^2+R)d`. The direct-minor alternative has `(R^2+R)d`.

## Why the formula remains fully finite if nu is not evaluated

The integer-polynomial data of all component recurrences determine `A`,
`W`, and `det(epsilon I+W W^T)` by fixed finite matrix products and a fixed
finite determinant. The latter has epsilon degree `R+1`. Every coefficient
has `n` degree at most `2R^2 d`: any term choosing more than `R` Gram entries
is zero because the Gram matrix has rank at most `R`. Thus the definition
of `nu` is at most `R+2` zero tests, each on a polynomial represented by at
most `2R^2 d+1` integer coefficients. The monic epsilon term ensures that
at least one tested coefficient is nonzero.

This is a finite, terminating coefficient definition involving only known
integers. It does not involve unknown target-sequence values, an unspecified
solution to a differential equation, or the future discovery of a telescoper.
Computing the numerical value of `nu` can simplify and accelerate evaluation,
but is not needed for the stated explicit determinant specification.

The deliverable should describe the result as **a scalar recurrence whose
polynomial coefficients are explicitly defined by determinants and finite
coefficient extraction**. The coefficients have not all been expanded into
integer arrays, and the very large upper bounds are not minimality claims.

## Implementation scope

At the time of this audit, `combine.py` can evaluate Gram coefficients modulo
a prime when the symbolic rank has separately been certified. Its
`evaluate_coefficients` helper intentionally requires that rank certificate.
If the final specification leaves `nu` as finite coefficient selection,
this helper is not a general evaluator for that final case. The finite
mathematical definition and its all-index proof remain valid; a claim of a
ready-made practical evaluator for an unevaluated `nu` would need additional
code or a separate exact-rank computation.
