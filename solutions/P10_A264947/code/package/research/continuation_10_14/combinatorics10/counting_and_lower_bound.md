# A264947: two-row counting and a rigorous recurrence-complexity exclusion

This note supplies a faster exact counting algorithm and an explicit modular
minor certificate. **It does not supply the scalar recurrence requested in
the original problem.** The other notes in this directory that mention
candidate singularities or guessing are exploratory.

## 1. Two independent pairs of rows

For a vector `c=(c0,c1,c2,c3)` of nonnegative integers with sum `2n`, let
`P_n(c)` count ordered pairs of length-`n` words on four labelled colors,
with unequal neighbors in each word and total color multiplicities `c`.
Let `F_n(c;a,b)` count the same objects with final letters `a,b`.
Swapping the two rows gives `F_n(c;a,b)=F_n(c;b,a)`.
Define

\[
 R_n(c;a)=\sum_b F_n(c;a,b),\qquad
 P_n(c)=\sum_{a,b}F_n(c;a,b).
\]

For every destination pair `(a,b)` and source count vector `c`,
inclusion--exclusion on the two forbidden preceding letters gives

\[
F_{n+1}(c+e_a+e_b;a,b)
=P_n(c)-R_n(c;a)-R_n(c;b)+F_n(c;a,b).\tag{1}
\]

This includes `a=b`: the two forbidden conditions concern different rows,
and their intersection still has cardinality `F_n(c;a,a)`. At `n=1`,
`F_1(e_a+e_b;a,b)=1`, and all other values vanish. Thus (1), with explicit
initial conditions, counts the definition for every length.

Splitting an ordered four-row array into its first and last pairs yields

\[
a_n=\frac1{24}\sum_{c_0+\cdots+c_3=2n}
 P_n(c)P_n(n\mathbf1-c),\qquad n\ge1,\tag{2}
\]

where a negative component makes `P` zero. Every color occurs exactly `n`
times, so the action of the 24 color renamings is free. Each orbit contains
exactly one word in first-appearance order `0,1,2,3`. This proves precisely
the division by 24 used in (2). The extension `a_0=1` is treated separately.

## 2. Symmetry compression and support

Color permutations act on count vectors and final-letter pairs. We store
only count vectors `c0<=c1<=c2<=c3`; there are ten unordered final-letter
types. When a predecessor vector is sorted, the same permutation is applied
to its letter labels. Any ambiguity between equal count components has no
effect, because interchanging those colors preserves the count vector and
the original counting definition.

A color occurs at most `ceil(n/2)` times in one proper word, and therefore
at most `2 ceil(n/2)<=n+1` times in a pair. All required states consequently
lie in

\[
0\le a\le b\le c\le 2n-a-b-c\le n+1.
\]

For each `a,b`, the stored interval for the third component is exactly

\[
\max(b,n-1-a-b)\le c\le\lfloor(2n-a-b)/2\rfloor.
\]

The first two components range over `0<=a<=floor(n/2)` and
`a<=b<=floor((2n-a)/3)`. A block-offset table permits constant-time indexing.
There are asymptotically `n^3/36` count states, and 28,070,362 at `n=1000`.

The orbit size of `c` is `24/prod_v m_v!`, where `m_v` is the multiplicity
of the count value `v` among the four components. Formula (2) is summed over
sorted vectors with this multiplicity. The complement's sorted form is
`(n-c3,n-c2,n-c1,n-c0)`.

`two_row_terms.cpp` stores the ten `F` values, four `R` values and `P`.
`two_row_terms_compact.cpp` stores ten continuation counts

\[
G_n(c;a,b)=P_n(c)-R_n(c;a)-R_n(c;b)+F_n(c;a,b)
\]

and `P`. Then (1) is a single predecessor lookup, followed by recomputing
the ten `G` values from the newly obtained `F` values. This is the same
exact recurrence with a different stored basis. The two implementations
agree through `n=400` modulo 1,000,000,007 and through `n=1000` modulo
65,521. The compact implementation additionally checks, at every completed
length, that all color-count states sum to the unrestricted two-row count
`16*9^(n-1)`. An independent row-by-row DP
from the original four-row definition agrees with the first implementation
for every `n=0,...,20`, using exact integer values before reduction.

## 3. A nonzero 961-by-961 determinant

The file `terms_mod_1000000007.txt` contains the results for `n=0,...,1000`
computed from (1)--(2), in the prime field with modulus `p=1000000007`.
Set

\[
M_{n,(j,k)}=n^k a_{n+j}\pmod p,
\quad n=1,\ldots,961,
\quad 0\le j,k\le30,
\]

ordering columns lexicographically by `(j,k)`. The independent, purely
integer elimination in `rank_minor.cpp` gives

\[
\boxed{\det M\equiv414167727\pmod{1000000007}.}\tag{3}
\]

In particular the determinant is nonzero. If

\[
\sum_{j=0}^{r}p_j(n)a_{n+j}=0\quad(n\ge1)
\]

held with `r<=30`, `deg p_j<=30`, and not all rational polynomials `p_j`
zero, clearing denominators and dividing the integer coefficient gcd would
give a primitive integer coefficient vector. Its reduction modulo **every**
prime is nonzero. Padding that vector with zeros would give a nonzero
element of `ker M`, contradicting (3). We have therefore proved:

> No nonzero rational-coefficient scalar P-recurrence of order at most 30
> and coefficient degree at most 30 can hold for A264947 at every `n>=1`.

This is a simultaneous order/degree exclusion. It does not bound either
quantity alone, and it does not exclude recurrences allowed to fail on an
arbitrarily long initial segment. It also does not apply automatically to
a hypergeometrically normalized sequence.

The extended compact run supplies every term through `n=1480` modulo
65,521 in `terms_mod_65521_extended.txt`. It gives two stronger exclusions:

| Order bound | Degree bound | Minor size | Determinant modulo 65,521 |
|---:|---:|---:|---:|
| 36 | 37 | 1406 | 41887 |
| 37 | 36 | 1406 | 33019 |

The same argument excludes both indicated rectangles of order/degree
pairs. The original 961-by-961 minor was also checked modulo 65,521 and
has determinant 52,641 there. Exact file hashes, matrix conventions and
all four witnesses are in `lower_bound_certificates.json`.

## 4. Reproduction

```sh
g++ -O3 -std=c++17 -fopenmp two_row_terms.cpp -o two_row_terms
./two_row_terms 1000 1000000007 terms_mod_1000000007.txt 4
g++ -O3 -std=c++17 rank_minor.cpp -o rank_minor
./rank_minor terms_mod_1000000007.txt 1000000007 30 30 1
```

The final line must report size 961 and determinant 414167727. The
enumeration took about seven minutes on the current machine; this timing
is a performance observation, not part of the mathematical certificate.

`scan_integer_minors.py` evaluates additional explicit minors. Each nonzero
result is a separate exact exclusion certificate for the displayed order
and degree, relative to its stated starting index. A zero minor would only
trigger further investigation; it would not prove a recurrence.
