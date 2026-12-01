# Independent audit of the A264947 spectral-to-Mellin bridge

Audited input: `../root/spectral_mellin_bridge10.md`.

## Outcome

The bridge is valid once the literal component differential-form certificates
are supplied and their amplitudes are checked against the stated changes of
variables. It does not require identification of a fiber period with the
original generating function. I found no missing ambient-period term in this
coefficient-level argument.

## Checks

1. The partial-fraction coefficient b(u) in equation (2) is obtained from the
   residue at s=1/u of the given one-row generating function. The polynomial
   part is -1/3, so the stated n>=1 restriction is necessary and correct.

2. The five multinomial coefficients and eigen-products in equation (3)
   are correct. For type 211, writing the expression as a product with the
   missing index omitted removes the artificial b_j=0 denominator. The
   relation product(lambda_i)=-3 gives the displayed eigenvalue.

3. Each traced spectral summand is rational in A,E,F. Its separate period
   can depend on the admissible torus; the proof consistently fixes the
   torus and only uses the contour-independent Laurent-polynomial sum.

4. The dominant-monomial choice of radii works for a finite list of nonzero
   Laurent polynomials. For algebraic denominators, first take the field
   norm and clear the rational denominator; both its nonzero numerator and
   denominator are included in the finite list. The complete inverse image
   of the torus in the finite etale cover is a closed cycle. Root ordering
   changes multiplicities by constants, not functions of the Mellin index.

5. Independently recomputing the type 4 coordinate determinant gives
   Omega=(1+y+3t)dX dy dt/(2t sqrt(Delta)), and multiplication by b_1^4
   gives exactly h_4/4. Thus the amplitude in the verified type 4
   certificate is the one needed for the original spectral summand.

6. The type 31 normalized Jacobian agrees with the two-root calculation:
   before z=tr, J=(r-1)(-r^2-2r+3z)(-2r^3-r^2+3z)/(2r^3).
   After z=tr this is the J in the bridge note. Reordering
   dX (du/u) dr and using du/u=-(dt/t+dr/r)/4 gives the stated positive
   factor 1/4 in the chosen orientation.

7. Repeated integration by parts is an exterior-calculus identity on the
   closed three-cycle. In particular
   (-1)^k d_t^k(t^(m-n-1))=(n+1-m)_k t^(m-n-k-1).
   The sign and the forward shift n+k-m are both correct. No independent
   fiber cycle or product of contours is assumed.

8. The source eigenvalues never vanish because their product is -3.
   Consequently the component-period identity holds for all integer Mellin
   indices. Reindexing to a forward recurrence therefore leaves no missing
   small positive indices. The empty-word convention is correctly excluded
   from the row spectral identity and must be handled separately if a final
   statement includes n=0.

9. Nonzeroness of the transformed recurrence follows from the largest
   derivative order: its degree in n cannot be cancelled by lower derivative
   orders, and its different monomials in t yield different shifts.

10. An Ore common left multiple annihilates the sum. Clearing denominators
    of the actual left-multiplier identities gives an all-index polynomial
    identity; removing a subsequent polynomial gcd at its integer roots
    would need additional treatment. The bridge explicitly preserves this
    distinction.

The remaining task at audit time is supplying and combining all component
operators. This note does not certify a component that has not yet passed
its own exact checks.
