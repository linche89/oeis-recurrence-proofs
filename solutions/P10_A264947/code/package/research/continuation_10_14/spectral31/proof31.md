# Type 31: an exact differential certificate and its coefficient recurrence

This note concerns one of the four nonconstant spectral components of
A264947. The full-sequence construction is in `../global10/`; the trace and
closed-cycle Mellin argument is in `../root/spectral_mellin_bridge10.md`.
A component equation alone is not an equation for the full sequence.

The files with the exact names `orbit31_operator.json` and
`orbit31_certificate.json` are written only after the complete independent
symbolic verification succeeds. Files ending in `_candidate.json`, modular
jet files, and CRT logs are discovery data and are not proof inputs.

## 1. The actual spectral amplitude

Put `A=e_1(w)`, `E=e_2(w)`, `F=e_3(w)`, with `prod w_i=1`. The spectral
roots solve

\[
p(\lambda)=\lambda^4-E\lambda^2-2F\lambda-3=0.
\]

For nonempty words, the corresponding spectral weights are

\[
b_i=\frac{A\lambda_i^2+2E\lambda_i+3F+4/\lambda_i}
 {4\lambda_i^3-2E\lambda_i-2F}.
\]

For the representative type-31 term choose
`u=lambda_1`, `r=lambda_2/u`, and `t=(u^4 r)^(-1)`. Write

\[
A=uX,\quad E=u^2e,\quad F=u^3f,\qquad
 e=1+r+r^2+3t,\quad f=-\frac{(1+r)(r+3t)}2.
\tag{1}
\]

The normalized spectral polynomial
`v^4-e v^2-2f v-3rt` has the two roots 1 and r. The normalized color
quartic and its discriminant are

\[
q(s)=s^4-Xs^3+es^2-fs+rt,\qquad
\Delta(X,r,t)=\operatorname{disc}_s q(s).
\tag{2}
\]

The color Vandermonde is `u^6 sqrt(Delta)`. With a consistent orientation,

\[
\Omega=\frac{dA\wedge dE\wedge dF}{V(w)}
=\frac14 J(r,t)\frac{dX\wedge dr\wedge dt}{t\sqrt\Delta},
\quad J=\frac{(r-1)(r-3t+2)(2r^2+r-3t)}{2r}.
\tag{3}
\]

For a direct check, differentiate `u=(rt)^(-1/4)`. The normalized Jacobian is

\[
\left(e_r-\frac e{2r}\right)
\left(f_t-\frac{3f}{4t}\right)
-\left(e_t-\frac e{2t}\right)
\left(f_r-\frac{3f}{4r}\right)=\frac J{4t}.
\]

The two spectral weights become

\[
b_1=\frac{X+2e+3f+4rt}{4-2e-2f},\qquad
b_r=\frac{Xr^2+2er+3f+4t}{4r^3-2er-2f}.
\]

Consequently the exact relative amplitude used in the computation is

\[
h_{31}=Jb_1^3b_r,
\qquad b_1^3b_r\Omega
=\frac14\frac{h_{31}\,dX\wedge dr\wedge dt}{t\sqrt\Delta}.
\tag{4}
\]

The factor depending on t is retained. Only the constant 1/4, the number
of equivalent ordered root choices, and the color-quotient factor 1/24
can be absorbed into the overall period constant. The spectral exponential
is exactly `t^(-n)`.

## 2. The elliptic connection identities

Use the row of one-forms

\[
\omega_i=\frac{X^i\,dX}{\sqrt\Delta},\qquad i=0,1,2.
\]

`connection.json` supplies two 3-by-3 rational matrices `C_r,C_t` and
six rational X-primitives. For `v=r,t`, their exact identities are

\[
-\frac12X^i\Delta_v
=\left(\sum_j(C_v)_{ij}X^j\right)\Delta
 +(S_{v,i})_X\Delta-\frac12S_{v,i}\Delta_X.
\tag{5}
\]

These are precisely
`partial_v omega_i=sum_j(C_v)_ij omega_j+d_X(S_v,i/sqrt(Delta))`.
The independent checker recomputes the discriminant of (2), multiplies
(5) by `4tG`, and checks six zero polynomials over the rationals.
No finite set of parameter substitutions is used.

One common polynomial denominator in r is

\[
\begin{aligned}
G={}&r(r-1)(r-9t)(r-t)(r-3t+2)(2r^2+r-3t)\\
&\cdot(r^2+2r+12t+1)\\
&\cdot(r^3-9r^2t+2r^2+6rt+r-t)\\
&\cdot(r^3-r^2t+2r^2+6rt+r-9t).
\end{aligned}
\tag{6}
\]

It has r-degree 15. The entries of `G C_r` and `G C_t` are polynomials
in r with rational functions of t as coefficients. The finite-pole and
infinity analysis that motivated this denominator is in `poles.json`.
The proof of the final operator does not rely on estimating a cohomology
dimension from these poles: the exact identities below are replayed directly.

## 3. X reduction and all Hermite identities

Write `h31=h_n/h_d`, where `h_d` is independent of X and `h_n` has
X-degree at most four. Let `Delta=sum_(j=0)^4 d_j X^j`. Put

\[
R_3=-\frac{d_1+2d_2X+3d_3X^2}{4d_4},
\quad
R_4=-\frac{d_0+\frac32d_1X+2d_2X^2+
                    \frac52d_3R_3}{3d_4}.
\]

Replacing `X^3,X^4` by `R_3,R_4` in `h_n` gives `h_red`. If `h_j`
is the coefficient of `X^j` in `h_n`, the exact primitive is specified by

\[
S_X=\frac{h_4X}{3d_4}+\frac{h_3}{2d_4}
              -\frac{5h_4d_3}{12d_4^2},
\quad
h_n-h_{\rm red}=(S_X)_X\Delta+\frac12S_X\Delta_X.
\tag{7}
\]

Thus the difference of the relative one-forms is
`d_X(S_X sqrt(Delta)/h_d)`. Define the row `N_raw` by

\[
\frac{h_{\rm red}}{h_d}=\sum_{i=0}^2\frac{(N_{\rm raw})_i}{G^3}X^i.
\]

The supplied certificate contains rows `f0,...,f16`, `binit`, and
`b0,...,b15`, each a polynomial in r with rational coefficients in t.
Put `M_r=G C_r`, `M_t=G C_t`. Its initial polynomial identity is

\[
N_{\rm raw}-f_0G^2-(b_{\rm init})_rG
 +2b_{\rm init}G_r-b_{\rm init}M_r=0. \tag{8}
\]

For every `k=0,...,15` the derivative identity is

\[
(f_k)_tG-f_kG_t+f_kM_t-f_{k+1}G
 -(b_k)_rG+b_kG_r-b_kM_r=0. \tag{9}
\]

These identities say that the initial amplitude reduces to `f0/G`, and
that each covariant derivative reduces to the next `f_k/G`, modulo exact
X and r forms. The checker clears only explicit denominators and verifies
(8) and all sixteen equations (9) in `Z[t,r]`. It never uses a truncated
Taylor expansion to decide whether a residual is zero.

## 4. The final scalar relation

The nine exact polynomial primitive directions are

\[
r^j e_i,\qquad i=0,1,2,\quad 0\le j\le4-2i,
\]

where `e_i` is the i-th coordinate row. Their covariant derivatives,
multiplied by G, are `G partial_r(r^j e_i)+(r^j e_i) M_r`.

The 26 entries of `certificate['relation']` provide a relation between
the 17 rows `f0,...,f16` and these nine exact directions. The first 17
entries equal `p_k(t)/p_16(t)` for the literal integer polynomials in
`orbit31_operator.json`. The checker verifies both this normalization
and the complete three-coordinate relation exactly. It proves

\[
L_{31}=\sum_{k=0}^{16}p_k(t)\partial_t^k,
\qquad L_{31}\left(\frac{h_{31}\,dX\wedge dr}{\sqrt\Delta}\right)
\text{ is an exact relative two-form.}
\tag{10}
\]

The polynomial degrees are

\[
(-1,243,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263),
\]

where degree -1 means `p_0=0`. The top polynomial is nonzero.
All literal coefficients and primitives are in the JSON files; they do not
involve unknown values of A264947.

## 5. Passage to an all-index component recurrence

The complete trace-cycle argument is proved independently in the companion
Mellin note. It applies (10) on a closed finite cover of a common color
torus, chosen to avoid the finitely many algebraic denominators. For every
integer Mellin index n, integration by parts gives

\[
\sum_{k,m}p_{k,m}(n+1-m)_k B_{31}(n+k-m)=0. \tag{11}
\]

The shifts `k-m` range from -247 to 6. Reindexing gives the explicitly
stored base recurrence of order 253 and coefficient degree 16,

\[
\sum_{j=0}^{253}c_j(n)B_{31}(n+j)=0,\qquad n\ge1. \tag{12}
\]

The program `mellin31.py` constructs the coefficients using
`p_(k,m) (n+j) falling_factorial k`, with `j=k-m+247`, and removes
only an integer content. It does not cancel an n-dependent common factor.
The n=0 convention for empty words is not used.

A later optimized operator can replace (12) only after an exact Ore
left-multiple identity is supplied. A finite-jet or modular candidate by
itself is not a replacement. The final global specification identifies
which proved recurrence it actually uses.

## Replay

From this directory, run

```bash
python verify_orbit31.py
python mellin31.py
```

The first command checks the original quartic, all six connections, the full
spectral Jacobian and amplitude, the X-reduction primitive, the initial
Hermite identity, all sixteen derivative identities, the operator
normalization, and the final exact relation. The second is the explicit
coefficient conversion justified by (11).
