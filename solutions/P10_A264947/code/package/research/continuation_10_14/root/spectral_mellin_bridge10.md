# A264947: the exact bridge from spectral component certificates to recurrences

This note proves the bridge needed to use the component computations in this
continuation. A differential equation for a fiber period is not automatically
the same differential equation for the original ordinary generating function.
The bridge below instead operates directly on the coefficients by integration
by parts on a closed algebraic cycle.

At the time this note was first written, all four component operators had not
yet been assembled into a common scalar operator. The lemma and the spectral
decomposition are exact; they must be combined with the actual verified
component certificates before claiming the original recurrence problem solved.

## 1. The spectral expansion, with its index convention

Put \(w=(w_1,w_2,w_3,w_4)=(x,y,z,(xyz)^{-1})\), and write
\(A=e_1(w),E=e_2(w),F=e_3(w)\). Let \(W_n(w)\) count one proper color
word of length \(n\). The elementary four-color transfer gives

\[
\sum_{n\ge0}W_n s^n=
\frac{1+As+Es^2+Fs^3+s^4}{1-Es^2-2Fs^3-3s^4}.
\tag{1}
\]

Let \(\lambda_i\) be the four roots of
\(p(u)=u^4-Eu^2-2Fu-3\). On the open set where they are distinct,
partial fractions of (1) give, for every \(n\ge1\),

\[
W_n=\sum_{i=1}^4 b_i\lambda_i^n,
\qquad
b_i=\frac{A\lambda_i^2+2E\lambda_i+3F+4/\lambda_i}
               {4\lambda_i^3-2E\lambda_i-2F}.
\tag{2}
\]

The generating function also has a constant polynomial part, \(-1/3\).
Thus (2) is not an identity for the natural empty-word value \(W_0=1\).
All sequence recurrences in this bridge are stated from \(n\ge1\).

Define five spectral terms

\[
\begin{aligned}
U_{4,n}&=\sum_i b_i^4(\lambda_i^4)^n,\\
U_{31,n}&=4\sum_{i\ne j}b_i^3b_j(\lambda_i^3\lambda_j)^n,\\
U_{22,n}&=6\sum_{i<j}b_i^2b_j^2(\lambda_i^2\lambda_j^2)^n,\\
U_{211,n}&=12\sum_{i\ne j}
 \left(\prod_{a=1}^4b_a\right)\frac{b_i}{b_j}
 \left(-3\frac{\lambda_i}{\lambda_j}\right)^n,\\
U_{1111,n}&=24\left(\prod_{a=1}^4b_a\right)(-3)^n.
\end{aligned}
\tag{3}
\]

The apparent ratio in \(U_{211,n}\) means the polynomial product with the
\(j\)-th factor omitted and the \(i\)-th factor doubled. This convention
removes any artificial issue when a \(b_j\) vanishes. The identity
\(\prod_i\lambda_i=-3\) explains its eigenvalue.

The multinomial theorem proves \(W_n^4=\sum_\sigma U_{\sigma,n}\).
Each \(U_{\sigma,n}\) is symmetric in the spectral roots and hence is a
rational function of \(A,E,F\). Its poles at root collisions may cancel only
after adding the five terms; no assertion that each summand is itself a
Laurent polynomial is needed.

On a common admissible color torus, set

\[
a_n^{(\sigma)}=
\frac1{24(2\pi i)^3}\int_{\mathbb T}
U_{\sigma,n}\,\Omega,\qquad
\Omega=\frac{dw_1}{w_1}\wedge\frac{dw_2}{w_2}\wedge\frac{dw_3}{w_3}.
\tag{4}
\]

Since \(W_n^4\) is a Laurent polynomial and its constant term is the
labelled balanced four-row count,

\[
a_n=\sum_\sigma a_n^{(\sigma)}\qquad(n\ge1).
\tag{5}
\]

The last component already has the recurrence
\(a_{n+1}^{(1111)}+3a_n^{(1111)}=0\).

## 2. Admissible cycles and algebraic coordinate changes

All rational denominators needed in finitely many component certificates
give finitely many nonzero algebraic functions of the color variables.
Their field norms give finitely many nonzero Laurent polynomials. Choose
an integer vector of radii exponents outside all the finitely many hyperplanes
where two monomials of one of these polynomials have the same weight. On
\(|w_i|=R^{v_i}\) for the three independent variables, with \(R\) sufficiently
large, each such polynomial has a unique dominant monomial and cannot vanish.

The color torus therefore avoids all poles and branch divisors required for
the computation. Its complete inverse image in the finite cover that orders
the spectral roots is a closed cycle. A trace of a chosen spectral term is
the integral over this complete inverse image divided by a constant covering
multiplicity. In particular no globally chosen single root branch on the
original torus is assumed.

One also passes, when useful, to the finite algebraic cover that supplies the
normalizing fourth or square root. These coverings only multiply periods by
constant integers. Rational differential-form identities established in the
coordinate function fields pull back to these cycles, so Stokes' theorem is
applicable. We may choose the initial color torus to avoid the additional
nonzero denominators of these coordinate maps and certificates by the same
dominant-monomial argument.

The elementary symmetric Jacobian is

\[
\Omega=\frac{dA\wedge dE\wedge dF}{V(w)},\qquad
V(w)=\prod_{i<j}(w_i-w_j),
\tag{6}
\]

with the ordering convention fixed by this equality. Reversing its sign
changes a component by a constant and has no effect on an annihilator.

## 3. Two illustrative exact Jacobians

For type 4, write \(u=\lambda_1\), \(t=u^{-4}\),
\(A=uX\), \(F=u^3y\), \(E=u^2(1-2y-3t)\). Let

\[
\Delta=\operatorname{disc}_s
\left(s^4-Xs^3+(1-2y-3t)s^2-ys+t\right).
\]

The Vandermonde scales as \(V=u^6\sqrt\Delta\). Direct differentiation
gives

\[
\Omega=
\frac12(1+y+3t)\frac{dX\wedge dy\wedge dt}{t\sqrt\Delta}.
\tag{7}
\]

The spectral weight is
\(b_1=(X+2-y-2t)/(2(1+y+3t))\). Consequently

\[
b_1^4\Omega=
\frac14 h_4(X,y,t)\frac{dX\wedge dy\wedge dt}{t\sqrt\Delta},
\qquad
h_4=\frac{(X+2-y-2t)^4}{[2(1+y+3t)]^3}.
\tag{8}
\]

This is exactly the amplitude used in the verified type-4 certificate,
up to the harmless constant \(1/4\), and the spectral eigenvalue is
\(\lambda_1^4=t^{-1}\).

For type 31, put \(u=\lambda_1\), \(r=\lambda_2/\lambda_1\),
\(z=u^{-4}\). The two spectral-root conditions give

\[
e=E/u^2=1+r+r^2+3z/r,
\qquad f=F/u^3=-(1+r)(r+3z/r)/2.
\tag{9}
\]

For the eigenvalue \(u^4r\), the Mellin variable is \(t=z/r\).
Hence \(z=tr\), and the color quartic is
\(s^4-Xs^3+es^2-fs+tr\). Define

\[
J=\frac{(r-1)(r-3t+2)(2r^2+r-3t)}{2r}.
\]

The exact three-form identity becomes

\[
\Omega=\frac14J\frac{dX\wedge dr\wedge dt}{t\sqrt\Delta}.
\tag{10}
\]

The two weights are

\[
b_1=\frac{X+2e+3f+4tr}{4-2e-2f},\quad
b_r=\frac{Xr^2+2er+3f+4t}{4r^3-2er-2f}.
\]

Thus the relative amplitude is precisely \(h_{31}=Jb_1^3b_r\).
The other component notes verify the corresponding full Jacobians and
amplitudes for types 22 and 211. In particular factors depending on \(t\)
are retained; only overall constants can be dropped without changing the
operator.

## 4. Mellin integration by parts

**Lemma.** Suppose a component has the form

\[
c_n=\int_\Gamma t^{-n}\phi(X,y,t)\,dX\wedge dy\wedge\frac{dt}{t},
\tag{11}
\]

on a fixed closed cycle avoiding its poles. Suppose an exact certificate
in the algebraic function field proves

\[
\sum_{k=0}^{d}p_k(t)\partial_t^k
   (\phi\,dX\wedge dy)=d_{X,y}\beta,
\qquad p_k(t)=\sum_m p_{k,m}t^m\in\mathbb Q[t].
\tag{12}
\]

Then, for every integer \(n\),

\[
\boxed{
\sum_{k,m}p_{k,m}(n+1-m)_k\,c_{n+k-m}=0.
}
\tag{13}
\]

Here \((a)_k=a(a+1)\cdots(a+k-1)\), including \((a)_0=1\).

**Proof.** Multiply (12) by \(t^{-n-1}dt\) and integrate. Its right-hand
side is an exact three-form, so the integral is zero. For the left-hand
side, repeated exterior differentiation of
\(f(X,y,t)dX\wedge dy\) permits integration by parts in \(t\) on the
closed cycle, without any assumption that the cycle is a product of fibers.
Each monomial contributes

\[
(-1)^k\partial_t^k(t^{m-n-1})
=(n+1-m)_k t^{m-n-k-1}.
\]

This is the integrand defining the indicated shifted component. All
denominators are fixed in advance and avoided by \(\Gamma\). This proves
(13). The source eigenvalues are nonzero since their product is \(-3\),
so the periods (11) make sense for negative as well as positive integers.
\(\square\)

The polynomial recurrence in (13) is nonzero whenever the differential
operator is nonzero: take the largest derivative order with nonzero
\(p_k\). Its degree-\(k\) contribution in \(n\) has distinct shifts for
distinct monomials of \(p_k\), so it cannot cancel identically.

Let \(j_{\min}\) and \(j_{\max}\) be the smallest and largest shifts
\(k-m\) that occur after collecting coefficients. Replacing the Mellin
index \(n\) by \(N-j_{\min}\) yields a forward recurrence of order
\(j_{\max}-j_{\min}\), involving only \(c_N,\ldots,c_{N+r}\).
Its degree in \(N\) is at most \(d\). Because the period identity holds
for all integer Mellin indices, the forward recurrence holds for every
\(N\ge1\), with no extra exceptional initial segment introduced by this
reindexing.

## 5. How the component certificates combine

For each of the four nonconstant spectral types, an exact verified fiber
certificate gives a nonzero polynomial recurrence by (13). The fifth type
has \(S+3\), where \(Sc_N=c_{N+1}\). A common left multiple of these
five operators in the Ore ring \(\mathbb Q(N)\langle S\rangle\), with
\(S f(N)=f(N+1)S\), annihilates the sum (5).

To obtain a recurrence valid at every \(N\ge1\), its exact left-multiplier
identities should also be retained. Clearing the denominators of both the
operator and all those multipliers produces a polynomial identity that is
valid even at previously exceptional denominator zeros. Dividing out a
common polynomial factor afterward requires separate treatment of its
integer zeros; it must not silently discard initial-index conditions.

This reduction is constructive once the literal component operators and
their certificates are supplied. It does not equate a residue ODE with the
ordinary generating function, and does not rely on a conjectural order or
degree bound inferred from numerical terms.
