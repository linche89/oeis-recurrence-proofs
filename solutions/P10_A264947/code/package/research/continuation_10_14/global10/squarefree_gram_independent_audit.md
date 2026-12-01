# Independent audit of the squarefree-characteristic-polynomial formula

Date: 2026-11-28.

## Conclusion and scope

The proposed formula is correct. It gives explicitly defined integer
polynomial coefficients for a nonzero scalar recurrence, without a rank
parameter or an unevaluated exponent \(\nu\). Its coefficient-degree bound
remains \((2R^2+R)d_\Sigma\).

The argument below supplies a proof using only Cayley–Hamilton, sums of
squares, and Gauss's lemma. A real-closed-field spectral theorem is valid
here but is not necessary.

This audit starts with the already established component recurrences,
the cleared state identity, and the semilinear first-dependence lemma.
It does not replace the spectral certificates or the Mellin/trace bridge.

## 1. Definition of the coefficients

Use the matrix \(W(n)\) from the component assembly, with \(R+1\) rows and
\(R\) columns. Set \(N=R+1\), \(F=\mathbb Q(n)\), and

\[
G=W W^T,\qquad \chi(z)=\det(zI_N-G).
\]

In \(F[z]\), take the monic gcd

\[
h(z)=\gcd_z(\chi,\partial_z\chi),\qquad
\psi(z)=\chi(z)/h(z).
\]

Since \(G\) has rank at most \(R<N\), zero is an eigenvalue, and the
squarefree polynomial \(\psi\) has exactly one factor \(z\). Thus

\[
\psi(z)=zq(z),\qquad q(0)\ne0.
\]

Let \(e_R\) denote the last standard column of \(F^N\), indexed from zero.
Define

\[
p=q(G)e_R,\qquad P_\ell(n)=B(n)p_\ell(n).
\tag{1}
\]

Every operation is on specified finite polynomial data. In particular,
the gcd is taken with \(n\) still an indeterminate.

## 2. Why the squarefree part annihilates this symmetric matrix

The field \(F=\mathbb Q(n)\) has the property

\[
\sum_j f_j(n)^2=0\quad\Longrightarrow\quad f_j=0\text{ for every }j.
\tag{2}
\]

For a direct proof, evaluate at real numbers outside the finitely many
poles of the rational functions. Every summand is nonnegative, so every
rational function vanishes on an infinite set and hence is identically
zero.

If a symmetric matrix \(S\) over \(F\) satisfies \(S^2=0\), then

\[
0=(S^2)_{ii}=\sum_j S_{ij}^2
\]

for every \(i\). Property (2) gives \(S=0\). More generally, a nilpotent
symmetric matrix is zero: choose a power of two at least as large as its
nilpotence exponent, and repeatedly apply this square-zero argument to
its symmetric powers.

In characteristic zero, \(\psi\) is the product of the distinct monic
irreducible factors of \(\chi\). Every multiplicity in \(\chi\) is at most
\(N\), so

\[
\chi\mid\psi^N.
\]

Cayley–Hamilton implies

\[
\psi(G)^N=0.
\]

The matrix \(\psi(G)\) is symmetric, because it is a scalar polynomial in
the symmetric matrix \(G\). The preceding nilpotence argument therefore
proves

\[
\boxed{\psi(G)=Gq(G)=0.}
\tag{3}
\]

This is the step that would be false for an arbitrary matrix, or for a
symmetric matrix over an arbitrary finite field. The sums-of-squares
property of \(\mathbb Q(n)\) is doing actual work.

## 3. Kernel and the last coefficient

For any column \(x\in F^N\),

\[
x^TGx=(W^Tx)^T(W^Tx).
\]

Using (2) shows

\[
\ker G=\ker W^T.
\tag{4}
\]

To prove the nonzero last coordinate without invoking diagonalization,
temporarily define the rational-function matrix

\[
E=q(G)/q(0).
\]

Write \(q(z)=q(0)+z a(z)\). Equation (3) gives

\[
q(G)^2=q(0)q(G),\qquad E^2=E,\qquad E^T=E,\qquad GE=0.
\tag{5}
\]

Moreover, if \(Gx=0\), then \(q(G)x=q(0)x\), so \(Ex=x\).
Thus \(E\) is the orthogonal projection onto \(\ker G\), understood
algebraically over \(F\).

The semilinear first-dependence argument in the assembly proof gives

\[
\operatorname{rank}_F W_{0:R-1}=\operatorname{rank}_F W.
\]

Consequently the last row is a rational linear combination of its
predecessors. There is a vector \(c\in\ker W^T=\ker G\) with \(c_R=1\).
By (5), \(Ec=c\), and hence

\[
c^TEe_R=(Ec)^Te_R=c_R=1.
\]

Therefore \(Ee_R\ne0\). Again using (2) and (5),

\[
E_{RR}=e_R^TEe_R=(Ee_R)^T(Ee_R)\ne0.
\]

It follows that

\[
\boxed{p_R=q(0)E_{RR}\ne0.}
\tag{6}
\]

This proof retains the essential last-row-span condition. Symmetry and
singularity alone would not guarantee that the selected last coordinate
of a kernel projection is nonzero.

The matrix \(E\) is only used inside the proof. The actual coefficient
formula (1) does not divide by \(q(0)\).

## 4. Integrality of the gcd, squarefree part, and recurrence coefficients

Let \(A=\mathbb Z[n]\), a UFD with fraction field \(F\). The characteristic
polynomial \(\chi\) is monic in \(z\) and belongs to \(A[z]\).
Both \(h\) and \(\psi\) are monic factors of \(\chi\) in \(F[z]\).

A monic factor of a monic polynomial over an integrally closed domain
has coefficients in that domain. One proof is that its coefficients are
elementary symmetric expressions in roots integral over \(A\), hence are
integral over \(A\); since those coefficients lie in \(F\), integral
closedness puts them in \(A\).

Equivalently, this follows directly from Gauss's lemma: write each monic
factor as a primitive polynomial over \(A\) divided by its leading
coefficient. The product of the two primitive numerators is primitive,
whereas it equals \(\chi\) times the product of their leading coefficients.
That product must therefore be a unit.

Thus

\[
h,\psi,q\in\mathbb Z[n,z],\qquad
p\in\mathbb Z[n]^N,\qquad P_\ell\in\mathbb Z[n].
\tag{7}
\]

No denominator clearing depending on a future index, and no cancellation
at an exceptional integer index, is hidden in (1).

## 5. The recurrence and all integer indices

Equation (3) gives \(Gp=0\), and (4) gives \(W^Tp=0\). This is a polynomial
identity because all entries are integer polynomials.

The independently established cleared state identity is

\[
W_\ell(n)u_n=B(n)a_{n+\ell}\qquad(n\ge1).
\]

Multiplying by \(p_\ell\) and summing yields

\[
\boxed{\sum_{\ell=0}^{R}P_\ell(n)a_{n+\ell}=0
\qquad(n\ge1).}
\tag{8}
\]

Since \(B\) is a product of nonzero shifted leading polynomials, it is
not the zero polynomial. Equation (6) gives \(P_R=Bp_R\ne0\).
Retaining \(B\) makes (8) valid even at its integer zeros. This supplies
a concrete nonzero recurrence of order \(R\); it does not establish that
\(R\) is the minimal possible order.

## 6. Degree bound

Write \(d_\Sigma\) for the sum of the component coefficient-degree bounds.
The assembly gives

\[
\deg_n W_{ij}\le R d_\Sigma,\quad
\deg_n G_{ij}\le w:=2R d_\Sigma,\quad
\deg_n B\le R d_\Sigma.
\]

Assign weight \(1\) to \(n\) and weight \(w\) to \(z\). Then

\[
\deg_w\chi=Nw.
\]

The upper bound follows from the determinant expansion; the monic term
\(z^N\) attains it. Weighted degree is additive under multiplication
of nonzero polynomials over the integral domain \(\mathbb Z[n,z]\).
If the monic factors \(h,\psi\) have \(z\)-degrees \(a,b\), their weighted
degrees are at least \(aw,bw\), and \(a+b=N\). Since their product has
weighted degree exactly \(Nw\), both lower bounds must be equalities.

It follows that

\[
\deg_w q=(\deg_z\psi-1)w\le Rw.
\]

For each term \(q_k(n)G^k\), its entrywise \(n\)-degree is at most
\(\deg_n q_k+kw\le Rw\). Therefore

\[
\boxed{\deg_n P_\ell\le(2R^2+R)d_\Sigma.}
\tag{9}
\]

The argument also covers \(w=0\): all relevant coefficient polynomials
are then constant in \(n\).

## 7. Specialization and implementation qualifications

The gcd in the definition is computed in \(\mathbb Q(n)[z]\), before
specializing \(n\). Recomputing a squarefree part after substituting a
particular \(n\) can change it when eigenvalues coalesce or the rank drops.
That recomputation is not automatically an evaluation of the fixed
polynomial coefficients in (1).

Reduction modulo a prime needs still more care. For example, over
\(\mathbb F_5\),

\[
W=\begin{pmatrix}1\\2\end{pmatrix},\qquad
G=W W^T=\begin{pmatrix}1&2\\2&4\end{pmatrix}
\]

satisfies \(G^2=0\) but \(G\ne0\). Its characteristic polynomial is \(z^2\),
whose squarefree part \(z\) does not annihilate \(G\). The corresponding
integer matrix has characteristic polynomial \(z(z-5)\); reducing this
integer identity remains valid, but taking a new finite-field squarefree
part discards a necessary factor.

Accordingly, a finite-field gcd of a specialized characteristic polynomial
must not be silently substituted for the characteristic-zero definition.
The proposed primary formula does not need that substitution: its
integrality, annihilation, leading nonzeroness, and degree bound have
already been proved over the exact polynomial ring.

The deliverable should identify the answer as a fixed finite
characteristic-polynomial/gcd/matrix-evaluation formula for the scalar
coefficients. It need not claim that the large coefficient arrays have
been expanded, or that the formula is an efficient numerical generator.
