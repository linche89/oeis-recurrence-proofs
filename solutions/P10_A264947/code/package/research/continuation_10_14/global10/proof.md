# An explicit determinant-defined scalar recurrence for the spectral sum

This is the auxiliary cofactor construction. The primary delivered formula
uses the squarefree characteristic polynomial and is proved in
`../root/squarefree_global_recurrence10.md`. That primary formula has no
rank-selection parameter. The cofactor formulas below remain useful for
independent checks and as an alternative finite coefficient definition.

This document defines every scalar recurrence coefficient by fixed products,
shifts, and determinants of the supplied integer component polynomials.
There are no unknown sequence values, unspecified telescopers, or coefficient
fitting steps in the definition. The component certificates and the spectral
Mellin bridge prove that these polynomials annihilate A264947 for n>=1 once
all five component inputs are present.

A file labelled `partial_spec.json` is only a construction test for a subset
of components. The final full-sequence specification must contain all five
labels 4, 31, 22, 211, and 1111.

## 1. Concrete input and integer matrices

For each spectral component i, let the supplied recurrence be

\[
\sum_{j=0}^{r_i}c_{i,j}(n)b_i(n+j)=0,\qquad n\ge1,
\tag{1}
\]

where every c_(i,j) is an explicit integer polynomial, and the last
polynomial is not identically zero. The actual component sequences include
the numerical multinomial factors, covering multiplicities, and the division
by 24 from the spectral decomposition. Multiplying a component by a fixed
constant does not change its supplied annihilator. Thus the target sum is
exactly a_n=sum_i b_i(n).

The 1111 input is c_0=3,c_1=1. No n=0 extension of the nonempty-row spectral
identity is used.

Set

\[
R=\sum_i r_i,\quad d_i=\max_j\deg c_{i,j},\quad d=\sum_i d_i,
\qquad D(n)=\prod_i c_{i,r_i}(n).
\tag{2}
\]

D is a nonzero integer polynomial. Form the block diagonal R-by-R integer
polynomial matrix A(n). The block for i has superdiagonal D(n), last row

\[
-c_{i,j}(n)\prod_{h\ne i}c_{h,r_h}(n),\qquad 0\le j<r_i,
\tag{3}
\]

and all other entries zero. For a block of size one, (3) is the entire block.
This construction uses polynomial products only, not division. Let v be the
row with 1 at the first coordinate of each block and 0 elsewhere.

Write u_n for the concatenated component states
(b_i(n),...,b_i(n+r_i-1)). Equation (1) gives the integer identity

\[
A(n)u_n=D(n)u_{n+1}\qquad(n\ge1). \tag{4}
\]

It remains valid when D(n)=0: the last row follows by multiplying the
original recurrence by the product of the other leading coefficients.
In particular no exceptional-index division is used in (4).

## 2. The fixed polynomial matrix whose cofactors are the answer

Define

\[
B(n)=\prod_{s=0}^{R-1}D(n+s),
\]

and the (R+1)-by-R polynomial matrix W with rows

\[
\boxed{W_\ell(n)=
\left(\prod_{s=\ell}^{R-1}D(n+s)\right)
 vA(n+\ell-1)\cdots A(n),\qquad0\le\ell\le R.}
\tag{5}
\]

Empty matrix products are the identity and empty scalar products are 1.
Equation (4), iterated only at indices >=1, proves

\[
\boxed{W_\ell(n)u_n=B(n)a_{n+\ell}\qquad(n\ge1).} \tag{6}
\]

The entire right side is cleared of denominators. Identity (6) is valid at
every integer n>=1, including all roots of all shifted leading coefficients.

Every entry of A has degree <=d, even if a component's leading coefficient
has smaller degree than its other coefficients. Indeed the degree of (3) is
at most d_i+sum_(h!=i)d_h. Every entry of W therefore has degree <=Rd.

All c_(i,j), block sizes, and block offsets are embedded in the final JSON
specification. Equations (2), (3), and (5) are consequently fixed, finite,
explicit integer-polynomial formulas.

## 3. The direct cofactor formula when full rank is certified

If the first R rows of W have nonzero determinant as a polynomial, define

\[
\boxed{p_\ell(n)=(-1)^{\ell+R}
\det W(n)_{\widehat\ell},\qquad0\le\ell\le R,} \tag{7}
\]

where W_(hat ell) is obtained by deleting row ell. Expanding a determinant
with a repeated column proves the polynomial identity

\[
\sum_{\ell=0}^R p_\ell(n)W_\ell(n)=0. \tag{8}
\]

The leading coefficient p_R is the determinant of the first R rows. A
single nonzero reduction at a stated integer n_0 modulo a stated prime p
proves that this integer polynomial is not identically zero. The modular
rank test is used only to establish this nonzeroness, not to conjecture (8).
Equation (8) is a universal determinant identity over the integers.

Combining (6) and (8) gives the explicitly defined scalar recurrence

\[
\boxed{\sum_{\ell=0}^R P_\ell(n)a_{n+\ell}=0,
\quad P_\ell(n)=B(n)p_\ell(n),\qquad n\ge1.} \tag{9}
\]

The last coefficient is a nonzero polynomial. Every coefficient has degree
at most

\[
\boxed{(R^2+R)d.} \tag{10}
\]

This is an upper bound, not a claim of minimal order or minimal degree.
The product B is deliberately retained. Cancelling it without addressing
its integer roots would not be an all-index argument.

## 4. A completely specified fallback if the component modules overlap

This section supplies a nonzero coefficient formula even if the full-rank
minor in Section 3 vanishes identically. It need not be used when a concrete
full-rank witness is available.

Work temporarily over the formally real field F=Q(n), and set
C(n)=A(n)/D(n). Let

\[
H_0=v,\qquad H_{j+1}(n)=H_j(n+1)C(n).
\]

Over F, W_j=B H_j. At the first linear dependence H_m in the span of
H_0,...,H_(m-1), shift its rational coefficients by n->n+1 and multiply on
the right by C(n). This expresses H_(m+1) in the span of H_1,...,H_m,
and therefore in the preceding span. Induction proves

\[
\operatorname{rank}_F W_{0:R-1}=\operatorname{rank}_F W=:q\le R.
\tag{11}
\]

No invertibility of the companion matrices is required for this argument.

Set G=W W^T and define the polynomial

\[
g(\varepsilon,n)=\det(\varepsilon I_{R+1}+G(n)).
\]

Let nu be its smallest exponent of epsilon having a coefficient which is
not the zero polynomial in n. This is a fixed finite operation on a
completely specified polynomial of epsilon degree R+1. Equivalently,
nu=R+1-q. Define

\[
\boxed{p_\ell(n)=[\varepsilon^{\nu-1}]
\operatorname{adj}(\varepsilon I_{R+1}+G(n))_{\ell,R}.}
\tag{12}
\]

These are again explicitly defined integer polynomials. Here is a direct
proof that they form a nonzero relation with p_R nonzero.

For a real rational-function field, a sum of squares can vanish identically
only if every summand vanishes. It follows that ker(G)=ker(W^T) and that
rank(G)=q. The coefficient of epsilon^(R+1-k) in g is, by Cauchy-Binet,

\[
\sum_{|I|=|J|=k}(\det W_{I,J})^2. \tag{13}
\]

It is zero for k>q and nonzero for k=q, proving the stated value of nu.
The adjugate identity

\[
G\operatorname{adj}(\varepsilon I+G)
+\varepsilon\operatorname{adj}(\varepsilon I+G)=g(\varepsilon,n)I
\]

has no adjugate coefficient below epsilon^(nu-1): every R-by-R cofactor
contains at most q columns from G in a nonzero determinant term. Comparing
the coefficient of epsilon^(nu-1) therefore shows Gp=0. Hence W^T p=0, which is
(8). The last entry in (12) is the corresponding principal cofactor, so

\[
p_R=[\varepsilon^{R-q}]
\det(\varepsilon I_R+W_{0:R-1}W_{0:R-1}^T).
\]

By (11) and Cauchy-Binet it is a nonzero sum of squares of q-by-q minors
of the first R rows of W. Thus p_R is not the zero polynomial. This argument
also avoids a possible error of merely assuming that an arbitrary kernel
vector has nonzero last coordinate.

Formula (9), with (12), is therefore a valid nonzero scalar recurrence for
every n>=1. Its coefficient-degree bound is

\[
\boxed{(2R^2+R)d.} \tag{14}
\]

The exponent nu depends only on the explicitly supplied component
polynomials. It never depends on unknown a_n. If a symbolic rank is
established separately, its integer value may replace the finite coefficient
selection in (12).

## 5. What the computation verifies

`combine.py` constructs the concrete specification, evaluates the exact
integer-polynomial W modulo a prime without dividing by leading coefficients,
and supplies a rank witness. It also computes signed maximal minors at good
specializations and checks their vector relation against every column of W.
The modular implementation uses only integer operations; it does not use
floating-point linear algebra.

When the direct formula is selected, a small set of substitutions in the
independently definition-derived A264947 sequence provides a diagnostic for
component normalization, shift directions, and assembly. Those finite
substitutions are additional checks. The all-index proof is (1)-(9), together
with the already verified component certificates and the spectral Mellin
bridge.

The determinant representation can be evaluated or expanded using the
provided finite formulas. Its possible large expanded size affects practical
evaluation, not whether the coefficients have been specified explicitly.
The completed result should report the actual R, input degree sum d, chosen
formula, and rank witness rather than call the displayed upper bounds minimal.
