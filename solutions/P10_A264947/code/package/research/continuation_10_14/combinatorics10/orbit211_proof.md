# A264947: a proved scalar differential operator for spectral type 211

The type-211 contribution now has an exact scalar differential equation
of order 9 and polynomial coefficient degree 151. Its ten coefficient
polynomials are in `orbit211_operator.json`; their degrees are

```
138, 139, 144, 145, 146, 147, 148, 149, 150, 151.
```

The complete rational certificate is `orbit211_certificate.json`.
`verify_orbit211.py` verifies it over the integers after clearing
denominators. It does not use modular arithmetic or compare finitely many
sequence terms. The modular and jet computations were discovery tools.

**Scope:** this is one of the five spectral types. An operator for this
two-form is not by itself an operator for the complete original generating
function. The remaining types and the trace/Mellin combination must also
be supplied. No minimality claim is made.

## 1. Spectral coefficients and the chosen type

Let `W_n` be the weighted generating polynomial of a single proper row.
For `n>=1`, writing the four roots of

\[
p(u)=u^4-Eu^2-2Fu-3
\]

as `lambda_i`, its partial-fraction decomposition is

\[
W_n=\sum_i b_i\lambda_i^n,\qquad
b_i=\frac{A\lambda_i^2+2E\lambda_i+3F+4/\lambda_i}
               {4\lambda_i^3-2E\lambda_i-2F}.
\]

The restriction `n>=1` matters: the rational row generating function has
a constant polynomial part. The type with one doubled root and one
omitted root has multiplicity 12 in `W_n^4`. Fix the doubled root `u` and
the omitted root `ru`, and set

\[
z=u^{-4},\quad A=uX,\quad E=u^2e,\quad F=u^3f,
\]

where

\[
e=1+r+r^2+3z/r,
\qquad f=-\frac{(1+r)(r+3z/r)}2.
\]

The normalized spectral polynomial

\[
p_*(s)=s^4-es^2-2fs-3z
\]

has roots `1,r,alpha,beta`, with `alpha beta=-3z/r`. The corresponding
type-211 eigenvalue is `-3/r`. Thus the Mellin parameter is

\[
t=-r/3,\qquad -3/r=1/t.
\]

The normalized color polynomial and discriminant are

\[
f_w(s)=s^4-Xs^3+es^2-fs+z,
\qquad \Delta=\operatorname{disc}_s f_w(s).
\]

For a root `a` of `p_*`,

\[
b_a=\frac{Xa^2+2ea+3f+4z/a}{4a^3-2ea-2f}.
\]

The resultant identity

\[
\prod_a b_a=-\frac{\Delta}{3\operatorname{disc}(p_*)}
\tag{1}
\]

follows from `p_*(s)=s f_w(-s)' -3 f_w(-s)` with the derivative interpreted
as the derivative of the polynomial `f_w(-s)`. Equivalently, put
`g(s)=f_w(-s)`; then `p_*=s g'-3g`, and
`Res(p_*,g)=z Delta`. Since the product of the roots of `p_*` is `-3z`,
the factors `z` cancel to give (1). This also explains why `Delta/b_r`
becomes a polynomial in `X` after cancelling its rational scalar factor.

## 2. The full Jacobian and amplitude

For the original elementary symmetric coordinates,

\[
\frac{dA\wedge dE\wedge dF}{\sqrt{\Delta_{\rm original}}}
=J\,\frac{dX\wedge(du/u)\wedge dr}{\sqrt\Delta},
\]

where

\[
J=(2e-4ze_z)f_r-(3f-4zf_z)e_r
=\frac{(r-1)(-r^2-2r+3z)(-2r^3-r^2+3z)}{2r^3}.
\]

Using `du/u=-dz/(4z)` and `dr=r dt/t`, the multiplicity-12 type-211
contribution has two-form amplitude

\[
\begin{aligned}
h(X,z,r)
&=-\frac{3rJ}{z}\left(\prod_a b_a\right)\frac{b_1}{b_r}\\
&=\frac{rJ\Delta b_1}{z\operatorname{disc}(p_*)b_r}.
\end{aligned}\tag{2}
\]

In particular, the factor `r=-3t` is retained. It is not discarded as
though it were a constant. The checker recomputes this Jacobian and (2).

To keep the discriminant polynomial integral, use

\[
D=16r^6\Delta,\qquad H=4r^3h,
\qquad \frac{H}{\sqrt D}=\frac{h}{\sqrt\Delta}.
\tag{3}
\]

The square root is defined by `sqrt(D)=4r^3 sqrt(Delta)` on the chosen
algebraic cover. Both `D` and the rational amplitude `H` are supplied in
`orbit211_setup.json`; `H` has degree 4 in `X`.

## 3. Three fiber forms and exact connection certificates

Use the forms

\[
\omega_i=\frac{X^i\,dX}{\sqrt D},\qquad i=0,1,2.
\]

For `v=z,r`, the saved connection and primitive satisfy all six identities

\[
-\tfrac12 X^iD_v
=\left(\sum_j C_v[i,j]X^j\right)D
  +(S_{v,i})_X D-\tfrac12 S_{v,i}D_X.
\tag{4}
\]

Thus differentiation of `omega_i` equals `sum_j C_v[i,j] omega_j` plus
the exact differential `d_X(S_{v,i}/sqrt(D))`. In the final parameter,
`C_t=-3 C_r` after `r=-3t`.

The connection was computed by weighted homogenization of the general
quartic connection. If `C_E,C_F` denote the general connection with fourth
elementary symmetric coordinate `z`, homogeneity gives

\[
C_z^{\rm general}
=\frac{\operatorname{diag}(-5,-4,-3)-2eC_E-3fC_F}{4z}.
\]

Pulling back `e(r,z),f(r,z)` and applying the basis factor `(4r^3)^{-1}`
gives the displayed `C_z,C_r`. This construction is not needed as a
trust assumption: `verify_orbit211_connection.py` clears denominators in
(4) and checks all coefficients exactly.

The reduction of powers `X^3,X^4` in the original amplitude is also exact.
Write `D=sum_{i=0}^4 d_i X^i`, and set

\[
R_3=-\frac{d_1+2d_2X+3d_3X^2}{4d_4},
\]

\[
R_4=-\frac{d_0+\frac32d_1X+2d_2X^2+\frac52d_3R_3}{3d_4}.
\]

For `H=sum h_i X^i`, replace `X^3,X^4` by `R_3,R_4` to obtain `H_red`.
The lost term has the explicit primitive

\[
\frac{H-H_{\rm red}}{\sqrt D}
=\partial_X\left[
\left(\frac{h_3}{2d_4}
+h_4\left(\frac{X}{3d_4}-\frac{5d_3}{12d_4^2}\right)\right)\sqrt D
\right].\tag{5}
\]

## 4. Finite twisted Hermite reduction

Apart from a scalar factor in `r`, a common denominator in `z` is the
squarefree polynomial of degree 8

\[
\begin{aligned}
G={}&(r-1)z(z-r^2)(9z-r^2)(3z-r^2-2r)(3z-2r^3-r^2)\\
&\cdot(12z+r(r+1)^2)\\
&\cdot((r-3)^2z-r^2(r+1)^2)\\
&\cdot((3r-1)^2z-r^2(r+1)^2).
\end{aligned}\tag{6}
\]

Its roots are distinct over `Q(r)`. Write `C_z=M_z/G`. At seven of the
finite poles the residue is nilpotent of exponent at most 3. At `z=0`
its characteristic polynomial is `lambda^2(lambda+3)`. These exact
identities are recorded in `orbit211_poles.json` and independently
recomputed by `orbit211_poles.py`.

With `R=M_z/G_z modulo G`, consequently

\[
R^3(R+3I)=0.
\]

For every positive integer `k`, an exact inverse is

\[
(R-kI)^{-1}
=-\frac Ik-\frac R{k^2}-\frac{R^2}{k^3}
-\frac{R^3}{k^3(k+3)}.\tag{7}
\]

This reduces each pole order greater than one, with its rational primitive
recorded. At infinity, in the weighted basis `omega_i/z^i`, the residue is

\[
R_\infty=-2I+\alpha E_{01}+\beta E_{02},
\]

\[
\alpha=-\frac{r(r+1)(r^2-4r+1)}{2(r-3)(3r-1)},
\qquad\beta=\frac{2r^4}{(r-3)(3r-1)}.
\]

The nilpotent part has square zero. Its elementary inverse reduces every
weighted polynomial degree at least 2. Thus each reduced numerator vector
`N/G` has

\[
\deg_z N_i\le9-i,
\]

giving a 27-dimensional ambient vector space over `Q(t)`. The six exact
rows are generated by primitives whose `i`-th coordinate is `z^j` for
`0<=j<=2-i`.

## 5. What the full certificate verifies

The certificate contains `f0,...,f9`, initial primitive `binit`, the nine
derivative primitives `b0,...,b8`, and the final 16 rational coefficients
(ten differential coefficients and six exact-row coefficients).

The checker first verifies the initial reduction of the actual amplitude
(2)--(5). For every `k=0,...,8`, it then verifies

\[
\nabla_t f_k=f_{k+1}+\nabla_z b_k,
\qquad \nabla_v B=\partial_v B+B C_v,
\tag{8}
\]

in the module modulo the already certified `X`-exact forms. Finally it
checks the claimed polynomial linear combination of `f0,...,f9` equals
a combination of the six exact rows. All these calculations clear one
scalar denominator in `t` and check zero polynomials in `Z[t,z]`.

The exact outcome is

\[
\sum_{k=0}^{9}p_k(t)\partial_t^k
\left(\frac{H(X,z,-3t)}{\sqrt{D(X,z,-3t)}}\,dX\wedge dz\right)
=d_X(\cdots)+d_z(\cdots),\tag{9}
\]

where every primitive is explicitly recoverable from (4), (5), (8) and
the supplied rational forms. No finite jet agreement is used to prove
(9). The largest integer coefficient in the differential operator has
328 bits; the largest integer in the rational certificate has 425 bits.

For a closed lifted three-cycle, the Mellin integration-by-parts identity
is

\[
\int t^{-n-1}t^m\partial_t^k\phi\,dt
=(n+1-m)_k\int t^{-(n+k-m)-1}\phi\,dt.
\]

It is this identity, together with the other spectral types, that connects
(9) to the original sequence recurrence. A separate optimized Euler
left multiple can reduce the resulting shift order substantially.

## 6. Reproduction

```sh
python verify_orbit211.py
```

The successful output ends with

```
ALL EXACT CHECKS PASS: component order9, t-degree151
```

The recorded run took approximately 104 seconds. The final verifier uses
Python and SymPy; the compiled modular discovery tools are not required
to trust or replay the proof.
