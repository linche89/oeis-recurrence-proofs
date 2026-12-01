# A264947: a proved scalar differential operator for spectral type 22

Date: 2026-11-28.

**Scope.** This is an exact proof for one spectral component of the
A264947 problem. The six-order differential operator, all rational
certificates, and its Mellin recurrence have been computed and checked
over rational function fields. The other spectral components and their
combination are needed for the recurrence of the original full sequence.

## 1. Original row spectrum

Let the four color weights have product one and let their elementary
symmetric functions be \(A_0,E_0,F_0,1\). The length-\(n\) row polynomial
with unequal adjacent colors has the spectral expansion, for \(n\ge1\),

\[
W_n=\sum_{i=1}^4 b_i\lambda_i^n,
\quad
p(\lambda)=\lambda^4-E_0\lambda^2-2F_0\lambda-3,
\]

\[
b_i=
\frac{A_0\lambda_i^3+2E_0\lambda_i^2+3F_0\lambda_i+4}
{\lambda_i p'(\lambda_i)}.
\tag{1}
\]

The expansion follows by partial fractions of the known row generating
function. Repeated-root specializations are recovered by continuity;
the proof may be performed on the generic algebraic cover.

In \(W_n^4\), type 22 consists of the unordered pairs \(\{i,j\}\),
each with multinomial weight

\[
6b_i^2b_j^2(\lambda_i\lambda_j)^{2n}.
\tag{2}
\]

Fix such a pair and normalize by

\[
\mu^2=\lambda_i\lambda_j,\qquad t=\mu^{-4},
\qquad a=\lambda_i/\mu,\quad b=\lambda_j/\mu,
\qquad q=a+b.
\]

Thus \(ab=1\), and the normalized spectral polynomial factors as

\[
(\lambda^2-q\lambda+1)(\lambda^2+q\lambda-3t).
\tag{3}
\]

Write the elementary symmetric functions of the normalized color
weights as \(U,E,F,t\). Comparing coefficients in (3) gives

\[
E=q^2-1+3t,\qquad F=-\frac{1+3t}{2}q.
\tag{4}
\]

The normalized color polynomial is

\[
s^4-Us^3+Es^2-Fs+t.
\tag{5}
\]

## 2. Symmetry quotient and the exact amplitude

Let

\[
H(q,t)=(1+3t)^2+2(1-3t)q^2,
\]

\[
N(U,q,t)=\operatorname{Res}_{\lambda}
\left(\lambda^2-q\lambda+1,
U\lambda^3+2E\lambda^2+3F\lambda+4t\right).
\tag{6}
\]

The two coefficients in (1) satisfy

\[
b_i b_j=-\frac{N(U,q,t)}{(q^2-4)H(q,t)}.
\tag{7}
\]

Indeed, differentiating (3) at its first two roots gives the denominator
\(-(a-b)^2\operatorname{Res}(\lambda^2-q\lambda+1,
\lambda^2+q\lambda-3t)=-(q^2-4)H\). The numerator is exactly (6).

Now put

\[
y=q^2,\qquad X=U/q.
\tag{8}
\]

This quotients the simultaneous sign symmetry \((U,q)\mapsto(-U,-q)\).
Both the resultant and the discriminant become polynomials in \(X,y,t\).
The factor of the differential is

\[
dU\wedge dq=\frac12\,dX\wedge dy.
\]

For compactness define

\[
\begin{aligned}
N={}&-\frac14\bigl(
-4X^2y+2Xty^2-12Xty-2Xy^2-4Xy
+3t^2y-16t^2\\
&\hspace{2.8cm}+4ty^2-30ty+32t-4y^2+11y-16\bigr),\\
J={}&-108X^2t^2y+108Xt^2y-18Xty^2+36Xty+2Xy^2\\
&+1296t^3+297t^2y-288t^2+36ty^2-90ty+16t-4y^2+y,\\
\Delta(X,y,t)={}&\frac14NJ,\\
H(y,t)={}&(1+3t)^2+2(1-3t)y.
\end{aligned}
\tag{9}
\]

Here \(\Delta\) is exactly the discriminant of (5) after (4) and (8),
not merely an auxiliary curve with the same first coefficients.

The two-variable amplitude to be annihilated is

\[
\boxed{
\omega_{22}=
\frac{N(X,y,t)^2}{(y-4)^2H(y,t)}
\frac{dX\wedge dy}{\sqrt{\Delta(X,y,t)}}.
}
\tag{10}
\]

## 3. The full three-form and its Mellin weight

No parameter-dependent factor has been suppressed in (10). To check this
directly, use

\[
A_0=\mu U,\quad E_0=\mu^2E,\quad F_0=\mu^3F,
\quad \mu=t^{-1/4}.
\]

The original and normalized discriminants satisfy
\(\Delta_0=\mu^{12}\Delta_{\rm norm}\). The Jacobian coefficient is

\[
E_qF_t-E_tF_q-
\frac{3E_qF-2EF_q}{4t}
=\frac{H(q,t)}{4t}.
\tag{11}
\]

Consequently, after multiplying by \((b_i b_j)^2\) and applying (8),

\[
\boxed{
(b_i b_j)^2
\frac{dA_0\wedge dE_0\wedge dF_0}{\sqrt{\Delta_0}}
=\frac18\,\omega_{22}\wedge\frac{dt}{t}.
}
\tag{12}
\]

Also \((\lambda_i\lambda_j)^{2n}=t^{-n}\). Thus the type-22
coefficient integrals are Mellin periods of (10) with weight
\(t^{-n}dt/t\), up to fixed constants and the trace over the finite
algebraic cover. Neither an extra power of \(t\) nor a varying scalar
prefactor is omitted. The global cycle and trace bookkeeping belongs
to the full-sequence assembly; (12) supplies its exact local form.

## 4. Exact reduction and the scalar operator

Use the three elliptic one-forms

\[
\omega_i=\frac{X^i}{\sqrt\Delta}\,dX,
\qquad i=0,1,2.
\]

`connection22.json` supplies two rational three-by-three matrices and
six cubic polynomials such that, for \(v=y,t\),

\[
\partial_v\omega_i
=\sum_j C_v[i,j]\omega_j
+d_X\left(\frac{S_{v,i}}{\sqrt\Delta}\right).
\tag{13}
\]

The independent verification checks the six exact identities

\[
-\frac12X^i\Delta_v
=\left(\sum_j C_v[i,j]X^j\right)\Delta
+S'_{v,i}\Delta-\frac12S_{v,i}\Delta_X.
\tag{14}
\]

The common denominator in the remaining variable can be taken as

\[
G=\frac{t(t-1)(9t-1)}9\,
y(y-4)(y+12t)H(y,t)B(y,t),
\tag{15}
\]

where

\[
B=(9t^2-10t+1)y^2+(-96t^2+32t)y+256t^2.
\]

Its degree in \(y\) is six. The parameter-only factor in (15) clears
denominators of the two connection matrices and is a unit over
\(\mathbb Q(t)\).

Let \(\nabla_vf=\partial_vf+fC_v\) for row vectors. Reducing the fourth
degree in \(X\) of (10), then applying exact Hermite reduction in \(y\),
gives rows \(f_k=N_k/G\), for \(0\le k\le6\), with explicit primitives
\(b_k=B_k/G\) such that

\[
\nabla_t f_k=f_{k+1}+\nabla_yb_k
\quad(0\le k<6).
\tag{16}
\]

The initial reduction has primitive \(b_{\rm init}/G^2\). All the
rows, primitives, and the final relation are in
`orbit22_certificate.json`, containing 311 literal rational functions.
There are no modular constants in this proof file.

The result is the explicit differential operator

\[
\boxed{\mathcal L_{22}=\sum_{k=0}^6p_k(t)\partial_t^k,}
\tag{17}
\]

whose complete integer coefficient arrays are in
`orbit22_operator.json`. Their degrees are

\[
(55,59,60,61,62,63,64),
\]

and their valuations at zero are

\[
(0,0,0,1,2,3,4).
\]

The file is the full formula, not a reference to an unperformed
computation. The checked final relation is a rational linear
combination of the seven rows in (16) and the six exact rows
\(\nabla_y(y^je_i)\), \(0\le i\le2\), \(0\le j\le2-i\).
Therefore \(\mathcal L_{22}\omega_{22}\) is exact in the two fiber
variables. Equations (13)–(16) provide the certificates that turn this
cohomological statement into ordinary rational identities.

## 5. The component recurrence

Write \(p_k(t)=\sum_mp_{k,m}t^m\), and let \(I_n\) be any of the
closed lifted Mellin periods of \(\omega_{22}\) occurring in (12).
Integration by parts in \(t\), with the measure \(dt/t\), gives

\[
\sum_{k,m}p_{k,m}(n+1-m)_k I_{n+k-m}=0.
\tag{18}
\]

The shift \(+1\) comes from \(t^{-n-1}dt\), and the subscript denotes
a rising factorial. Indeed,
\((-1)^k\partial_t^k t^{m-n-1}
=(n+1-m)_k t^{m-n-k-1}\).
The required integrations by parts are applications of exact forms on
the closed cycle; no product decomposition of that cycle is assumed.

The shifts \(k-m\) range from \(-58\) to 2. Setting \(n=N+58\)
gives the fully explicit order-60 polynomial recurrence

\[
\sum_{j=0}^{60}r_j(N)I_{N+j}=0,
\qquad \deg r_j\le6.
\tag{19}
\]

The 61 coefficient polynomials are supplied in
`orbit22_mellin_recurrence.json`, generated directly from the proved
operator by `mellin_recurrence22.py`. Its leading coefficient is

\[
195510(N+59)(N+60)^2(N+62)(N+66)(N+67),
\]

which never vanishes for \(N\ge1\). Its trailing coefficient is

\[
-40776630827326796256990750158715\,
N^3(N-3)(N+1)(N+2).
\]

The zero at \(N=3\) is a zero of the trailing coefficient, so it does
not obstruct forward generation. Formula (19) applies to the original
spectral coefficient interpretation when \(N\ge1\), since all its
sequence indices are then at least one.

## 6. A proved reduction to recurrence order 12

The preferred component recurrence is now

\[
\boxed{\sum_{j=0}^{12}\widetilde r_j(N)I_{N+j}=0,
\qquad \deg\widetilde r_j\le54,
\qquad N\ge1.}
\tag{20}
\]

Its complete coefficient arrays are in
`orbit22_recurrence_order12.json`. This trades a larger coefficient
degree for a much smaller recurrence order than (19), which is useful
when combining the five spectral types.

Here is the exact certificate. Let \(\theta=t\partial_t\), and express
the already proved operator (17) in that basis using
\(t^k\partial_t^k=\theta(\theta-1)\cdots(\theta-k+1)\).
After the known scalar prefactor, call the resulting order-six operator
\(L_\theta\). The file `orbit22_small_54_12.json` gives

\[
Q_\theta=\sum_{k=0}^{54}q_k(t)\theta^k,
\qquad \deg q_k\le12.
\]

The full polynomial identity supplied in
`orbit22_small_54_12_multiplier.json` is

\[
\boxed{
S(t)^{49}Q_\theta
=\sum_{j=0}^{48}N_j(t)S(t)^j\theta^jL_\theta.
}
\tag{21}
\]

All entries are explicit integer polynomials. The degree of \(S\) is
48, and \(\deg N_j=48(48-j)\). The verifier checks (21) exactly by
fraction-free Ore pseudo-division, using
\(\theta f=f\theta+t f'\). Starting with `rem=Q_theta`, its descending
step is

\[
N_j=\operatorname{rem}_{6+j}/T,
\qquad
\operatorname{rem}\leftarrow
S\operatorname{rem}-N_j\theta^jL_\theta,
\]

where the known leading coefficient of \(L_\theta\) is \(TS\).
Each polynomial division is exact, the highest term cancels at each
step, and the final remainder is identically zero. This verifies (21)
without rational-function coefficient swell and without relying on the
modular reconstruction used to discover \(Q_\theta\).

The Mellin rule in this basis is particularly simple:

\[
t^m\theta^k\longmapsto (n-m)^k I_{n-m}.
\]

Therefore
\(\widetilde r_j(N)=\sum_k q_{k,12-j}(N+j)^k\), which is precisely
the literal recurrence file. Its leading coefficient factors as

\[
-(N+11)(N+12)^2(N+14)(N+18)(N+19)P_{48}(N).
\]

`optimized_verification22.json` supplies both \(P_{48}\) and
\(P_{48}(N+1)\). All 49 coefficients of the latter are strictly
positive, so the leading coefficient never vanishes at an integer
\(N\ge1\). No finite leading-coefficient exception is being omitted.

## 7. Replaying the proof

Run

```bash
python research/continuation_10_14/spectral22/verify_orbit22.py
python research/continuation_10_14/spectral22/verify_optimized22.py
```

The first program independently reconstructs the spectral resultant,
the color discriminant, and the Jacobian in (11), rather than trusting
the stored connection to specify the intended problem. It then checks
all six connection identities, the original amplitude reduction, all
six derivative/Hermite identities, and the final polynomial relation
over \(\mathbb Q(t,y)\). The formal-input replay took 51.809 seconds and passed; its transcript is
`formal_replay22.log`.

The modular jet engine and Chinese-remainder reconstruction remain optional
discovery tools; the minimal proof package does not require them. The final
verifiers use neither numerical data nor modular evidence. The stabilized lifting by 13 primes is not what
proves the operator: the final exact rational identities do.

The optimized operator was reconstructed from 18 primes and then
verified by the independent integer identity (21). The completed
pseudo-division construction took about 185 seconds. A second, read-only
checker, `verify_optimized22.py`, reads the frozen 49 multiplier polynomials
and evaluates (21) by Horner steps, without polynomial division or candidate
reconstruction. It also independently converts the original differential
operator to the Euler basis, recomputes every Mellin coefficient by the
binomial formula, and checks the leading-coefficient positivity certificate.
This complete frozen-artifact replay passed in 97.538 seconds, recorded in
`optimized_replay22.json` and `optimized_replay22.log`. Both checkers read
only formal proof files.

The optional GMP accelerator
implements exact signed Kronecker multiplication with a strict digit
bound and falls back to ordinary SymPy integer multiplication when the
shared library is absent. The accelerator is not needed to state or
replay the polynomial proof. Its source and an independent comparison
against ordinary multiplication are supplied as
`integer_poly_fast.cpp` and `integer_poly_fast.py`.

The full A264947 recurrence still requires all spectral types and the
global trace/cycle argument. This note proves type 22 and supplies its
complete explicit data without claiming that it alone is the full
sequence.
