# A264947: a nonzero scalar recurrence with a fixed finite coefficient formula

Date: 2026-11-28.

This construction eliminates the need to choose an as-yet-uncomputed generic
rank or a lowest nonzero epsilon coefficient. It uses the characteristic
polynomial and a monic polynomial gcd of a completely specified integer
matrix. These are finite algebraic operations on supplied integer inputs.
It does not assert that the large scalar coefficient polynomials have been
expanded into monomial arrays.

## 1. The literal component inputs

The spectral/Mellin proof provides these five recurrences, all valid for
`n>=1`:

| Type | File | Forward order | Coefficient degree |
|---|---|---:|---:|
| 4 | `../recurrence10/orbit4_recurrence_order5.json` | 5 | 24 |
| 22 | `../spectral22/orbit22_recurrence_order12.json` | 12 | 54 |
| 31 | `../spectral31/orbit31_recurrence_order253.json` | 253 | 16 |
| 211 | `../combinatorics10/orbit211_recurrence_order145.json` | 145 | 9 |
| 1111 | `b(n+1)+3b(n)=0` | 1 | 0 |

Write the coefficients as `c_(i,j)(n)`, `0<=j<=r_i`, in exactly the
ascending-power conventions in those files. The last coefficient of every
component is a nonzero integer polynomial. The component sequences include
all constant trace and multinomial factors, and their sum is exactly A264947
for nonempty row length. Hence

\[
R=416,\qquad d=\sum_i\max_j\deg c_{i,j}=103.
\]

The following formulas specify an actual scalar P-recurrence, not just a
closure theorem asserting that some recurrence exists.

## 2. A division-free state matrix

Set

\[
D(n)=\prod_i c_{i,r_i}(n),\qquad
B(n)=\prod_{s=0}^{415}D(n+s).
\]

Form the block diagonal `416 x 416` matrix A(n). In block i its
superdiagonal entries are D(n), its last row is

\[
-c_{i,j}(n)\prod_{h\ne i}c_{h,r_h}(n),\qquad 0\le j<r_i,
\]

and its other entries are zero. For the size-one block, the last-row rule
is its entire entry. Let v select and add the first coordinate of each
block. Form the `417 x 416` polynomial matrix W with rows

\[
W_\ell(n)=
\left(\prod_{s=\ell}^{415}D(n+s)\right)
 vA(n+\ell-1)\cdots A(n),\qquad 0\le\ell\le416.
\tag{1}
\]

Empty products are respectively 1 and the identity matrix. Every entry of
A has degree at most 103 and every entry of W has degree at most 42848.

For the concatenated vector u_n of the five component states, their
recurrences give

\[
A(n)u_n=D(n)u_{n+1},\qquad
W_\ell(n)u_n=B(n)a_{n+\ell}.\tag{2}
\]

Both equalities are polynomial identities and hold at every integer n>=1,
even if a leading coefficient vanishes. No division at an integer index
is used in (2).

## 3. The coefficient formula, with no unresolved rank parameter

Put

\[
G(n)=W(n)W(n)^{\mathsf T},\qquad
\chi(z,n)=\det(zI_{417}-G(n)).
\]

The gcd in the next display is the monic gcd with respect to z over
`Q(n)`:

\[
\boxed{
q(z,n)=\frac{\chi(z,n)}
 {z\,\operatorname{gcd}_z(\chi(z,n),\partial_z\chi(z,n))}.
}
\tag{3}
\]

Let e_416 be the last coordinate column. Define the 417 scalar coefficients
by matrix evaluation of the polynomial q:

\[
\boxed{
(P_0(n),\ldots,P_{416}(n))^{\mathsf T}
=B(n)\,q(G(n),n)e_{416}.
}
\tag{4}
\]

Then the promised scalar recurrence is

\[
\boxed{\sum_{\ell=0}^{416}P_\ell(n)a_{n+\ell}=0
\qquad\text{for every integer }n\ge1.}
\tag{5}
\]

All operations in (1), (3), and (4) are fixed finite polynomial operations,
shifts, matrix multiplication, one characteristic polynomial, and one
polynomial gcd. All input arrays are supplied. The formulas contain no
unknown values of a_n, unknown telescopers, unbounded parameter searches,
or a rank that must be guessed before the expression is defined.

The gcd is performed before specialization of n. Computing a new gcd at an
exceptional integer n is not, in general, the specialization of (3).

## 4. Proof of integrality, annihilation, and nonzeroness

Let K=Q(n). It is a formally real field: a sum of squares of rational
functions can be zero only if every summand is zero. This also follows by
evaluating at real numbers outside the finitely many poles.

Write `psi=chi/gcd(chi,chi_z)`, the squarefree part of chi. Since W has more
rows than columns, G is singular and z divides chi. Squarefreeness implies

\[
\psi=zq,\qquad q(0,n)\ne0\text{ in }K.\tag{6}
\]

All monic factors of the monic polynomial chi in K[z] belong to
`Z[n,z]`. This is Gauss's lemma over the UFD `Z[n]` (equivalently, its
integral closedness). In particular the monic gcd, psi, and q in (3) are
integer polynomials in n and z. Thus every P_ell in (4) is in `Z[n]`.

### Annihilation without a diagonalizability assumption

Every irreducible factor of chi occurs in psi, and its multiplicity in
chi is at most 417. Hence `chi` divides `psi^417`. Cayley--Hamilton gives

\[
\psi(G)^{417}=0.
\]

The matrix `psi(G)` is symmetric, since G is symmetric. A symmetric
nilpotent matrix S over a formally real field is zero: S^2 is nilpotent,
so its trace is zero, while

\[
\operatorname{tr}(S^2)=\sum_{i,j}S_{ij}^2.
\]

Every entry must therefore vanish. Applying this to `S=psi(G)` proves

\[
Gq(G)=\psi(G)=0.\tag{7}
\]

For p=q(G)e_416, equation (7) gives Gp=0. Then

\[
0=p^{\mathsf T}Gp
=(W^{\mathsf T}p)^{\mathsf T}(W^{\mathsf T}p),
\]

so `W^T p=0`. Combining this relation with (2) proves (5).

### The last coefficient is not the zero polynomial

This point is necessary: applying an arbitrary universal determinant
identity could otherwise give the zero recurrence.

Over K, put `C=A/D` and define

\[
H_0=v,\qquad H_{j+1}(n)=H_j(n+1)C(n).
\]

One has `W_j=B H_j`. At the first linear dependence of H_m on the
preceding rows, shift its coefficients by n->n+1 and multiply by C(n).
It expresses H_(m+1) in the same preceding span. Induction proves

\[
\operatorname{rank}_K(W_0,\ldots,W_{415})
=\operatorname{rank}_K W.
\tag{8}
\]

Thus `ker W^T` contains a vector whose last coordinate is 1. Also
`ker G=ker W^T`, by the same sum-of-squares argument as above.

Set

\[
E=\frac{q(G)}{q(0,n)}.
\]

By (7), its image lies in ker G. On ker G, it acts as the identity,
because all positive powers of G vanish there. Hence E is a symmetric
idempotent projection onto ker G. By (8), its last row cannot be zero.
Therefore

\[
E_{416,416}=(E^2)_{416,416}
=\sum_j E_{416,j}^2\ne0.
\]

Since q(0,n) and B(n) are nonzero, equation (4) yields

\[
\boxed{P_{416}(n)\not\equiv0.}\tag{9}
\]

Consequently (5) is a nonzero scalar recurrence involving shifts through
416. Its actual smallest nonzero shift, or its minimal possible order,
is not being asserted here.

## 5. An explicit coefficient-degree bound

Give n weight 1 and z weight `w=2Rd=85696`. The entries of G have n-degree
at most w, and the monic characteristic polynomial chi has weighted degree
exactly `417w`. Weighted degrees of nonzero polynomial products add.
Since the monic factors in `chi=gcd(chi,chi_z) * z * q` have weighted
degree at least their respective z-degree times w, it follows that

\[
\operatorname{wdeg}q=(\deg_z q)w\le416w.
\]

Each term `q_j(n) G(n)^j` has n-degree at most `416w`. Multiplication
by B adds at most `416*103=42848`. Therefore

\[
\boxed{\deg P_\ell\le(2R^2+R)d=35\,692\,384.}\tag{10}
\]

This is a deliberately uniform upper bound, not the actual expanded degree
and not an efficiency claim. The determinant/gcd representation is much
smaller to store than expanding to this bound.

## 6. What is and is not needed from rank computations

The characteristic-polynomial formula (3)-(5) and proof above do not depend
on any computed generic rank. The nine explicit common-factor kernel
columns and a nonzero 406-by-406 finite-field minor give the additional
rigorous bounds

\[
406\le\operatorname{rank}_{Q(n)} W\le407.
\]

Several good specializations have rank 406; n=1 has rank 405. These
specializations alone do not prove the generic rank equals 406. This
unresolved optional refinement is not used in (3)-(10).

The companion epsilon-adjugate formula in `../global10/proof.md` is also
valid when its exponent is selected by its specified finite polynomial
operation. Checks of its ninth and tenth epsilon coefficients against
independent A264947 terms are supplemental diagnostics. They must not be
mislabelled as a numerical evaluation of the unexpanded global squarefree
gcd at every integer n.

No minimal-order result, compact expanded recurrence, absence of all
positive-index leading zeros, or external peer review is claimed.
