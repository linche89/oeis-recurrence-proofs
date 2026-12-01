# A264947: a proved scalar recurrence for the spectral type 4 component

## Scope

This is an exact component result. It is not, on its own, a recurrence for the
sum A264947. The remaining spectral types are 31, 22, 211, and 1111; a common
left multiple of their recurrences is still needed to finish that sum.

For the type 4 component we now have:

- an explicit differential identity of order 6 with polynomial coefficients
  of maximum degree 27;
- a complete rational certificate, checked over Q(t,y), not only modulo primes;
- its direct Mellin conversion to a recurrence of order 23 and degree 6;
- an exactly certified Euler left multiple giving a smaller recurrence of
  **order 5 and degree 24**, which is the preferred input for combining modes;
- a leading coefficient that is nonzero at every positive integer index.

The literal integer coefficients are in `orbit4_operator.json` and
`orbit4_recurrence.json`. The 405 rational functions in
`orbit4_certificate.json`, together with the six connection certificates in
`orbit4_connection.json`, specify all finite identities in the proof below.
`verify_orbit4.py` replays them using exact arithmetic; on the current machine
it takes about 43 seconds. Modular Taylor jets and CRT were used for discovery
only. They are not premises of this proof.

## 1. The exact spectral summand

Put w=(x,y0,z0,(x y0 z0)^(-1)), let A,E,F be its first three elementary
symmetric functions, and let

\[
p(u)=u^4-Eu^2-2Fu-3.
\]

For distinct roots lambda_i of p, the one-row polynomial from the main
A264947 derivation satisfies, for n>=1,

\[
W_n(w)=\sum_{i=1}^4 b_i(w)\lambda_i(w)^n,
\quad
b(u)=\frac{Au^2+2Eu+3F+4/u}{p'(u)}.
\tag{1}
\]

This follows by partial fractions of

\[
\sum_{n\ge0}W_n(w)s^n
=\frac{1+As+Es^2+Fs^3+s^4}{1-Es^2-2Fs^3-3s^4}.
\]

The possible polynomial part affects n=0 only. Raising (1) to the fourth
power gives the five spectral multiplicity types. Type 4 is

\[
\sum_i b_i(w)^4\lambda_i(w)^{4n}. \tag{2}
\]

Individual spectral summands can have collision poles and their periods need
not be integers. We fix one allowed Laurent torus throughout, and trace on the
finite root cover. Their sum is the original Laurent polynomial W_n(w)^4.
No positivity or contour-independence is asserted for individual summands.

## 2. Normalized coordinates and the exact Mellin form

On the cover p(u)=0, put

\[
z=u^{-4},\qquad A=uX,\quad F=u^3y,\quad
E=u^2(1-2y-3z).
\]

Thus the normalized color roots have characteristic polynomial

\[
q(s)=s^4-Xs^3+(1-2y-3z)s^2-ys+z.
\]

Let Delta=disc_s q and V^2=Delta. Define

\[
B=2(1+y+3z),\qquad N=X+2-y-2z,\qquad h=N^4/B^3.
\tag{3}
\]

Then b(u)=N/B. The original Vandermonde equals u^6 V. A direct
Jacobian calculation gives, with compatible orientations,

\[
\frac{dA\wedge dE\wedge dF}{V_{\rm original}}
=\frac{1+y+3z}{2zV}\,dX\wedge dy\wedge dz.
\tag{4}
\]

Consequently the contribution of (2) is a fixed nonzero numerical multiple
of the period

\[
B_4(n)=\int_{\Gamma_4}z^{-n}\,
\frac{h(X,y,z)}{V(X,y,z)}\,
 dX\wedge dy\wedge\frac{dz}{z}. \tag{5}
\]

The numerical factor in (4), after multiplication by b(u)^4, is exactly
1/4 times h/V. It is independent of n and z, so it does not alter any
annihilating recurrence. The cycle Gamma_4 is the pushforward of the entire
finite-cover lift of the original torus, with its multiplicities retained.
There is no extra unrecorded division by a covering degree.

All finitely many rational certificates below can be integrated on an
allowed torus. Their denominators, including root-cover collision factors,
have nonzero norms which are Laurent polynomials in the original variables.
Choose a generic weight vector for which each of this finite list of Laurent
polynomials has a unique largest-weight monomial, then choose radii R to
these weights for sufficiently large R. The dominant monomial makes each
norm nonzero uniformly on the torus. The torus and its finite-cover lift are
closed. The original Laurent-polynomial count is unchanged by this choice
of radii.

In particular (5) does not assert that a varying two-dimensional period of h
is the original generating function. The conversion below uses integration
by parts on the closed three-cycle directly.

## 3. A rank-three exact connection

Hereafter write t for z. Set

\[
\omega_i=X^i\,dX/\sqrt{\Delta},\qquad 0\le i\le2.
\]

The supplied matrices C_y,C_t and cubic polynomials S_(v,i) satisfy the six
literal identities

\[
-\tfrac12X^i\Delta_v
=\left(\sum_j C_v[i,j]X^j\right)\Delta
 +(\partial_XS_{v,i})\Delta-\tfrac12S_{v,i}\Delta_X,
\quad v=y,t. \tag{6}
\]

Thus partial_v omega_i equals sum_j C_v[i,j] omega_j modulo an X-exact
form. These identities were solved as seven-by-seven coefficient systems and
are checked again directly against the defining quartic discriminant by the
verifier.

A common denominator for the y-connection, and for the t-connection up to
factors in Q(t), is

\[
\begin{aligned}
G={}&(y+3t+1)(y^2+4ty+4t^2-4t)
(y^2+12ty+36t^2-4t)\\
&\times\bigl(8y^3+(36t-1)y^2+(54t^2-30t)y
 +27t^3+18t^2+3t\bigr).
\end{aligned}\tag{7}
\]

Write M_y=G C_y and M_t=G C_t; their entries lie in Q(t)[y]. For a row vector
f, use the covariant derivatives

\[
\nabla_v f=\partial_v f+f C_v. \tag{8}
\]

The finite-dimensional reduction was discovered from the facts that the
finite residues are nilpotent and the weighted residue at infinity has
characteristic polynomial (lambda-1)(lambda+2)^2. Those facts explain the
computation, but the final certificate below is verified independently of
these reduction choices.

## 4. The finite certificate

Write Delta=sum_(i=0)^4 d_i X^i, with d_4=-27t^2. The exact reductions of
X^3 and X^4 modulo X-exact one-forms are

\[
R_3=-\frac{d_1+2d_2X+3d_3X^2}{4d_4},
\qquad
R_4=-\frac{d_0+\frac32d_1X+2d_2X^2+\frac52d_3R_3}{3d_4}.
\tag{9}
\]

Replace X^3 and X^4 in N^4 by R_3 and R_4, obtaining a polynomial of degree
at most two in X. The difference is explicitly

\[
S_X\Delta+\tfrac12S\Delta_X,
\quad
S=\frac{X}{3d_4}+\frac{[X^3]N^4}{2d_4}
 -\frac{5d_3}{12d_4^2}. \tag{10}
\]

After division by B^3, this is the derivative of S sqrt(Delta)/B^3.
The verifier checks (10) as an identity of rational functions.

The certificate stores vectors N_k(y,t) for 0<=k<=6, vectors B_k for
0<=k<=5, and B_init. Put f_k=N_k/G and b_k=B_k/G. All N_k have component
bounds deg_y N_(k,i)<=9-i. Let N_raw/G^3 be the X-reduced initial
amplitude, using (9). The first three exact polynomial identities are

\[
N_{\rm raw}-N_0G^2
=(\partial_yB_{\rm init})G-2B_{\rm init}G_y+B_{\rm init}M_y. \tag{11}
\]

For each k=0,...,5, the next three identities are

\[
(\partial_tN_k)G-N_kG_t+N_kM_t-N_{k+1}G
=(\partial_yB_k)G-B_kG_y+B_kM_y. \tag{12}
\]

These say that the original two-form is represented by f_0 modulo exact
forms, and that partial_t of the form represented by f_k is represented by
f_(k+1), modulo exact forms.

Finally the certificate gives c_0,...,c_6 and six d_(i,j), with
0<=i<=2 and 0<=j<=2-i, for which

\[
\sum_{k=0}^6 c_k f_k
 +\sum_{i=0}^2\sum_{j=0}^{2-i}
 d_{i,j}\,\nabla_y(y^j e_i)=0. \tag{13}
\]

All entries are rational functions with integer numerator and denominator
polynomials. Let p_k be the integer polynomial coefficients in
`orbit4_operator.json`. The verifier checks c_k=p_k/p_6, all of
(11)-(13), and every identity (6). The p_k have degrees

\[
(-\infty,22,23,24,25,26,27),\qquad p_0=0,\ p_6\ne0. \tag{14}
\]

Equations (6), (10)-(13) prove that

\[
L\left(h\,dX\wedge dy/V\right),
\quad L=\sum_{k=0}^6p_k(t)\partial_t^k,
\]

is exact in X,y. If an expanded total primitive is wanted, it is specified
without any solving step by recursively accumulating b_init and b_0,...,b_5
under the covariant t-derivative and then applying the six explicit
X-certificates (6). The checked finite chain is a compact exact certificate
for that expanded identity.

## 5. Mellin conversion and all-index recurrence

On a closed three-cycle avoiding the poles, integration by parts gives

\[
\int z^{-n-1}z^m\partial_z^k\phi\,dz
=(n+1-m)_k\int z^{-(n+k-m)-1}\phi\,dz, \tag{15}
\]

with a rising factorial on the right. X-exact and y-exact terms vanish by
Stokes after multiplication by z^(-n-1) and wedging with dz. This works for
the closed lifted three-cycle in (5); no factorization into independent
contours or horizontal family of cycles is required.

Writing p_k(z)=sum_m p_(k,m) z^m, the shifts k-m range from -21 to 2.
After shifting n by 21 the recurrence is

\[
\boxed{\sum_{\ell=0}^{23}r_\ell(n)B_4(n+\ell)=0},
\quad
r_\ell(n)=\sum_{k=0}^6p_{k,k+21-\ell}(n+\ell)^{\underline{k}},
\tag{16}
\]

up to the common numerical gcd removed in the JSON. All 24 polynomials are
supplied explicitly. Their degrees are at most 6. The leading coefficient
in that normalization is

\[
\boxed{r_{23}(n)=-4508(n+22)(n+23)^2(n+25)(n+30)(2n+49).} \tag{17}
\]

It has no zero for n>=1. The trailing coefficient is

\[
r_0(n)=90087466582479060288\,n^3(n+1)^2(n+2).
\]

The component period (5) is defined at every integer n because u is nonzero
on the finite cover. Its recurrence therefore has no missing small-index
case. For the original row spectral decomposition, use n>=1 as in (1).
The empty-array convention must be checked separately when the full
recurrence is eventually assembled.

## 6. Preferred order-five recurrence

A second, fully checked operator is provided in
`orbit4_small_24_5.json`. It is written using theta=t*d/dt, has order 24
in theta, and its coefficients have degree at most five in t. This is an
operator of higher differential order but a recurrence of lower shift order.
It is not inferred merely from numerical agreement.

Let L_theta be the primitive Euler form of L, obtained by replacing
partial_t^k by t^(-k) theta^(underline k), multiplying by t^2, and removing
the common scalar polynomial. Its leading coefficient is T(t)S(t), where
S has degree 18 and is the apparent factor. The new operator is Q. The
file `orbit4_small_24_5_multiplier.json` supplies nineteen integer
polynomials N_0,...,N_18 and S, and the literal identity

\[
\boxed{S^{19}Q=\sum_{j=0}^{18}N_jS^j\theta^j L_\theta.} \tag{18}
\]

The check is polynomial multiplication in the Ore ring Z[t]<theta>, with
rule theta f=f theta+t fprime. The numerator degrees range from zero to
324; their largest integer coefficient has 1,407 bits. The replay takes
about two seconds. There are no unknown functions, unevaluated linear
systems, or modular assumptions in (18).

Multiplying an X,y-exact form by a function of t and differentiating it in
t preserves X,y-exactness. Since S is a nonzero polynomial, (18) therefore
proves the new exact differential identity. Dividing by S^19 only adds a
finite set of poles, already accommodated by the allowed-cycle argument.

Write Q=sum_(k=0)^24 sum_(m=0)^5 q_(k,m) t^m theta^k. The preferred
recurrence, with every literal coefficient in
`orbit4_recurrence_order5.json`, is

\[
\boxed{\sum_{j=0}^5\left(\sum_{k=0}^{24}
q_{k,5-j}(n+j)^k\right)B_4(n+j)=0,\qquad n\ge1.} \tag{19}
\]

A common integer gcd is removed in the supplied JSON. Its leading
coefficient has the factorization

\[
(n+4)(n+5)^2(n+7)(n+12)(2n+13)P_{18}(n).
\]

Although P_18 has a negative constant coefficient, **every coefficient of
P_18(n+1) is positive**. The verifier checks the stronger statement that
every coefficient of the entire leading coefficient after substituting
n+1 is positive. Hence the recurrence has no exceptional positive index.
No claim is made here that order five or degree 24 is minimal.

## Reproduction

Run `python verify_orbit4.py`, then `python orbit4_mellin.py`, then
`python verify_small_operator_fractionfree.py orbit4 24 5`. No C++ compiler,
finite-field arithmetic, CRT reconstruction, or initial-series data is
needed for these exact verifications. The discovery scripts are retained
separately so that the route to the certificate is also reproducible.
