# A172572 and A172671: proof of both exact conjectured recurrences

Date: 2026-11-28.

This note proves the original order-three, degree-nine recurrence for
A172572 and the original order-four, degree-thirteen recurrence for
A172671. The proof is a finite rational matrix certificate derived from
Gaussian integration by parts. It does not infer an order bound from
finitely many sequence values. No historical-priority claim is made.

## 1. Exact coefficient and Gaussian representations

Let epsilon be -1 or +1. Put

\[
P_\epsilon(x_1,\ldots,x_6)
=\frac12\left((x_1+\cdots+x_6)^2+
\epsilon(x_1^2+\cdots+x_6^2)\right).
\]

For epsilon=-1 this is e_2, whose monomials are precisely the allowed
binary rows of sum two. For epsilon=+1 it is h_2, whose monomials also
include x_i^2 and hence exactly the allowed rows with entries 0,1,2.
Every monomial has coefficient one. Ordering 3n rows therefore gives

\[
a_\epsilon(n)=[x_1^n\cdots x_6^n]P_\epsilon(x)^{3n}.
\tag{1}
\]

Define polynomials Q_n=Q_n^\epsilon by

\[
\exp(xt+\epsilon t^2/2)
=\sum_{n\ge0}Q_n(x)\frac{t^n}{n!}.
\tag{2}
\]

Let Z be a real standard Gaussian. The identity

\[
\mathbb E\prod_{i=1}^6
\exp(Zx_i+\epsilon x_i^2/2)=\exp(P_\epsilon(x))
\]

follows from the Gaussian moment-generating function. It can also be
read purely coefficientwise as an identity of formal power series:
only a finite polynomial Gaussian moment is used for each coefficient.
Because the total degree on the left side of (1) is 6n and P is
quadratic, extraction from exp(P) gives

\[
\boxed{a_\epsilon(n)=\frac{(3n)!}{(n!)^6}
\mathbb E[Q_n(Z)^6].}
\tag{3}
\]

No six-dimensional Gaussian with a possibly indefinite covariance is
being introduced: Z is one ordinary real Gaussian, for both signs.

## 2. Differential and contiguous relations

Differentiation and coefficient comparison in (2) give

\[
Q_n'=nQ_{n-1},\qquad
Q_{n+1}=xQ_n+\epsilon nQ_{n-1}.
\tag{4}
\]

For n>=1 let y=Q_n and z=Q_{n-1}. Then also

\[
z'=\epsilon(y-xz).
\tag{5}
\]

For n=1 this remains true: Q_0'=0 and Q_1-xQ_0=0.
Let

\[
M_{r,k}=\mathbb E[Z^r y(Z)^{6-k}z(Z)^k],
\qquad r\ge0,\ 0\le k\le6.
\]

Write I_k=M_{0,k}. Parity in (2) shows M_{r,k}=0 whenever r+k is odd.
Gaussian integration by parts applied to x^r y^(6-k) z^k gives

\[
\boxed{
(1+\epsilon k)M_{r+1,k}
=rM_{r-1,k}+(6-k)nM_{r,k+1}
{}+\epsilon kM_{r,k-1}.
}
\tag{6}
\]

A term with a zero prefactor is omitted. The Gaussian-weighted
polynomial vanishes at both infinite endpoints, so there are no
unverified boundary terms.

### Plus sign: four base moments

For epsilon=+1, the coefficient k+1 in (6) never vanishes. For r>=1,

\[
M_{r,k}=
\frac{(r-1)M_{r-2,k}+(6-k)nM_{r-1,k+1}
{}+kM_{r-1,k-1}}{k+1}.
\tag{7}
\]

This reduces every required moment to the four even base moments
I_0,I_2,I_4,I_6.

### Minus sign: three base moments

For epsilon=-1, taking r=0,k=1 in (6) gives

\[
I_0=5nI_2.
\tag{8}
\]

Thus the base moments reduce to I_2,I_4,I_6. For k not equal to one,
(6) again decreases r. The exceptional mixed moment with k=1 can be
eliminated by combining (6) at k=0,1,2:

\[
\boxed{
M_{r,1}=
\frac{rM_{r-1,0}+5nrM_{r-1,2}+20n^2M_{r,3}}
{4n+r+1},\qquad r\ge1.
}
\tag{9}
\]

The moment M_(r,3) in the numerator is reduced by (6) to moments of
strictly lower r. The denominator 4n+r+1 is positive for n>=1,r>=1.
Hence (7), or (6) together with (8)-(9), is a terminating exact
algorithm expressing every needed moment in the stated finite basis.

## 3. Explicit transfer matrices

At n+1, (y,z) is replaced by (xy+epsilon*n*z,y). Consequently

\[
I_k(n+1)=
\sum_{j=0}^{6-k}\binom{6-k}{j}
(\epsilon n)^jM_{6-k-j,j}(n).
\tag{10}
\]

Reducing these moments using Section 2 gives the following exact
matrices, with V_(n+1)=T(n)V_n.

For epsilon=+1 use V=(I_0,I_2,I_4,I_6)^T. Then

\[
T_+(n)=
\begin{pmatrix}
3(2n+1)(29n^2+29n+5)&15n^2(76n^2+95n+28)&75n^4(4n+3)&7n^6\\
(76n^2+57n+9)/3&241n^2(2n+1)/3&35n^4&0\\
4n+1&21n^2&0&0\\
1&0&0&0
\end{pmatrix}.
\tag{11}
\]

For epsilon=-1 use V=(I_2,I_4,I_6)^T. Then

\[
T_-(n)=
\begin{pmatrix}
\dfrac{3n(102n^4+204n^3+145n^2+43n+5)}{(n+1)(2n+1)}
&
-\dfrac{9n^4(62n^2+93n+36)}{2(n+1)(2n+1)}
&
-\dfrac{5n^6}{2(n+1)}
\\
\dfrac{n(62n^2+31n+5)}{2n+1}
&
-\dfrac{60n^4}{2n+1}
&
0
\\
5n&0&0
\end{pmatrix}.
\tag{12}
\]

All displayed denominators are nonzero for n>=1. The checker constructs
these matrices by (6)-(10); it does not read them as an unexplained
ansatz. As an internal consistency check, it also proves
I_0(n+1)=5(n+1)I_2(n+1) symbolically for the minus case.

Since Q_1(x)=x and Q_0(x)=1, the initial vectors are

\[
V^-_1=(3,1,1)^T,\qquad V^+_1=(15,3,1,1)^T.
\]

The original counts are recovered by

\[
a_-(n)=\frac{(3n)!}{(n!)^6}(5n,0,0)V^-_n,\qquad
a_+(n)=\frac{(3n)!}{(n!)^6}(1,0,0,0)V^+_n.
\tag{13}
\]

This is a concrete all-n representation derived from the original
count, with dimensions three and four respectively.

## 4. Exact certificates for the original scalar operators

Let p_0(n),...,p_d(n) be the literal OEIS coefficients, in ascending
shift order, where d=3 for A172572 and d=4 for A172671. They are
explicitly embedded in original_operator() in hermite_proof.py and
were transcribed from the primary sources listed below.

Define

\[
B_0(n)=I,\qquad
B_j(n)=T(n+j-1)\cdots T(n)\quad(j\ge1),
\]

\[
g_j(n)=
\frac{\prod_{u=1}^{3j}(3n+u)}
{\prod_{u=1}^{j}(n+u)^6},
\]

and let ell_-(n)=(5n,0,0), ell_+(n)=(1,0,0,0).
The exact certificate is the rational row-vector identity

\[
\boxed{
\sum_{j=0}^d p_j(n)g_j(n)\ell_\epsilon(n+j)B_j(n)=0.
}
\tag{14}
\]

The checker expands and cancels each of the three or four entries as
an element of Q(n); every numerator is identically zero. This is a
finite algebraic certificate of an all-parameter identity, not a
comparison at finitely many n.

Multiplying (14) by (3n)!/(n!)^6 V_n and using (13) yields precisely

\[
\sum_{j=0}^d p_j(n)a_\epsilon(n+j)=0
\qquad(n\ge1).
\]

All certificate denominators are nonzero throughout that range. The
natural empty-array value a(0)=1 also satisfies the original recurrence
at n=0, as checked exactly from the first four/five counts. Thus both
original recurrences hold for all n>=0 under this extension.

For clarity, the minus-sign coefficients are

\[
\begin{aligned}
p_3={}&(n+2)(n+3)^5(2n+5)(62n^2+217n+191),\\
p_2={}&-9(n+2)(3n+7)(3n+8)
(5084n^6+68634n^5+383756n^4+1137319n^3\\
&\qquad+1884032n^2+1653960n+601185),\\
p_1={}&-9(3n+4)(3n+5)(3n+7)(3n+8)
(31372n^5+313720n^4+1227805n^3\\
&\qquad+2354425n^2+2220988n+827860),\\
p_0={}&20250(n+1)(3n+1)(3n+2)(3n+4)(3n+5)(3n+7)(3n+8)
(62n^2+341n+470).
\end{aligned}
\]

The longer plus-sign coefficients are retained verbatim in the checker
and transfer_matrices.json records both compact transfer systems.

## 5. Independent definition checks

The checker also evaluates the sixth Gaussian polynomial moments
directly and counts rows from the original array definition by an
integer dynamic program. For n=0,...,8 all three representations agree:
the original row DP, direct polynomial integration, and the transfer
system. Initial values include

- A172572: 1,90,67950,90291600,154700988750,306407299538340.
- A172671: 1,90,202410,747558000,3536978063850,19292117692187340.

These finite checks check implementations and transcription. The
general proof is Sections 1-4.

Run:

    python hermite_proof.py

Dependencies: Python 3 and SymPy 1.14.0.

## 6. Asymptotic corollaries by the local central limit theorem

Choosing each allowed row uniformly expresses the count as
M^(3n) times a lattice probability, with M=15 or21. The first five
coordinates of a row have mean (1/3,...,1/3). Their covariance is
lambda*I+c*J, with

\[
(\lambda,c)=
\begin{cases}
(4/15,-2/45),&\epsilon=-1,\\
(8/21,-4/63),&\epsilon=+1.
\end{cases}
\]

Thus det(Sigma)=lambda^5/6. In either case, the differences of allowed
row vectors generate all of Z^5: rows e_i and e_i+e_j occur in the
five-coordinate projection, and their differences generate the unit
vectors. Therefore the lattice span is one, with no periodic multiplier.

The finite-support lattice local central limit theorem gives

\[
a_\epsilon(n)\sim
\frac{\sqrt6\,M^{3n}}{(6\pi\lambda n)^{5/2}}.
\]

Equivalently,

\[
a_-(n)\sim
\frac{25\sqrt{15}}{128\pi^{5/2}}\frac{3375^n}{n^{5/2}},
\]

\[
a_+(n)\sim
\frac{3^{3n+1/2}7^{3n+5/2}}
{2^{19/2}\pi^{5/2}n^{5/2}}.
\]

The latter is exactly Kotesovec's listed asymptotic conjecture for
A172671. One may prove the required local limit directly by Fourier
inversion: the lattice-span calculation makes the characteristic
function have modulus strictly less than one away from zero; its
quadratic Taylor expansion near zero gives the five-dimensional
Gaussian integral. Finite support provides the Taylor remainder and
uniform domination. This asymptotic argument is independent of the
recurrence certificate.

## Primary sources for the target formulas

- https://oeis.org/A172572
- https://oeis.org/A172671/internal
- Kauers and Koutschan, Some D-Finite and Some Possibly D-Finite
  Sequences in the OEIS, Journal of Integer Sequences 26 (2023), §4.2:
  https://cs.uwaterloo.ca/journals/JIS/VOL26/Koutschan/kout4.pdf

The two retrieved OEIS records list the recurrences as conjectures
dated 2023-02-26. This note supplies explicit proofs; failure to find
an earlier proof is not being used to claim historical priority.
