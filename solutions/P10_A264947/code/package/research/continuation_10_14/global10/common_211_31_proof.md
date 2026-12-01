# Exact common factor for types 211 and 31; nine global kernel columns

`common_211_31_order4.json` supplies five integer polynomials of degree 19.
With the forward shift S, write their operator as
`H=sum_(j=0)^4 h_j(n) S^j`. The exact integer companion-remainder checker
proves that H is a right factor over `Q(n)[S]` of both the formal type 211
order 145 recurrence and the formal type 31 order 253 recurrence.

The check does not use target-sequence data. Given arbitrary four initial
values for a solution of H, it propagates all subsequent values as four
linear forms in the initials, clearing each new denominator by the shifted
leading polynomial `h_4(n+k)`. It simultaneously evaluates each supplied
large operator on those forms. In both cases all four final integer
polynomial residuals are exactly zero. This is a finite algebraic identity
over `Z[n]`, so it proves inclusion for all solutions over the rational
function field. The detailed timings, coefficient hashes, and exact results
are in `common_211_31_verification.json`; `verify_common21131.py` replays them
using `../combinatorics10/verify_common_factor.cpp`.

The same method separately proves the supplied common order 4 factor of
types 22 and 211 in `../combinatorics10/common_22_211_order4.json`.
Finally S+3 is a right factor of both type 211 and type 1111: this follows
immediately from the literal polynomial identities
`sum_j c_j(n)*(-3)^j=0`, replayed in `kernel_certificate.py`.

For a paired common factor of order g, let E_j(n) be the forward companion
row expressing its j-th shifted value in its g arbitrary initial values.
Place E_j in the first member's state block, -E_j in the second member's
state block, and zero elsewhere. This gives g rational-function columns Z.
The exact factor inclusions imply

\[
A(n)Z(n)=D(n)Z(n+1)C_H(n),\qquad vZ(n)=0.
\]

Therefore every global Krylov row annihilates these columns: WZ=0 over
`Q(n)`. The pair 22/211 contributes 4 columns, 211/31 contributes 4 more, and
211/1111 contributes 1, giving 9 in total.

Their independence has an especially short exact certificate. In the
global block order 4,31,22,211,1111, take rows

\[
258,259,260,261,5,6,7,8,270.
\]

Only initial unit-vector rows of the common companions occur there. The
resulting 9-by9 minor is a constant integer matrix with diagonal blocks
`I_4,-I_4,1`, and determinant 1. Thus the nine columns are independent over
`Q(n)` without any specialization assumption. Consequently rank(W)<=407.

At n=7 modulo 1,000,000,007, the explicit 406-by406 minor recorded in
`rank_witness_n7.json` has determinant 353,334,395. This proves rank(W)>=406.
Both bounds are exact. They do not identify the rank as 406, and the primary
squarefree-characteristic recurrence does not require that identification.
