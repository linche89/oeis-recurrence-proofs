# P10 — A264947: proven recurrences for balanced 4×n arrays with proper rows

**Status: solved.** The precise scope is below. The question from Kauers–Koutschan (arXiv:2303.02793) asked for a *provable recurrence*. This folder provides:

1. **Main explicit result.** For n ≥ 1, a(n) = a⁽⁴⁾(n) + a⁽³¹⁾(n) + a⁽²²⁾(n) + a⁽²¹¹⁾(n) + a⁽¹¹¹¹⁾(n), five *spectral components*. Each satisfies an explicit, proven P-recurrence with integer polynomial coefficients, valid for every n ≥ 1:

   | type | order | degree | leading coefficient |
   |---|---|---|---|
   | 4 | 5 | 24 | (n+4)(n+5)²(n+7)(n+12)(2n+13)·P₁₈(n) |
   | 22 | 12 | 54 | −(n+11)(n+12)²(n+14)(n+18)(n+19)·P₄₈(n) |
   | 31 | 253 | 16 | −κ(2n+509)∏(n+c), 248 ≤ c ≤ 260 |
   | 211 | 145 | 9 | κ′(n+143)⋯(n+152) |
   | 1111 | 1 | 0 | u(n+1) + 3u(n) = 0 |

   No leading coefficient vanishes at any n ≥ 1, so the system computes all terms from finitely many initial values. The coefficient arrays are in `certificates/research/continuation_10_14/{recurrence10,spectral22,spectral31,combinatorics10}/*_recurrence_order*.json`.
2. **Expanded scalar recurrence.** The [primitive integer coefficient table](certificates/actual41_primitive.json.gz) gives a recurrence of order **41**, degree **844**, and height **5101 bits** for every positive index. Of its 35,490 positions, 35,486 are nonzero. Row j and column k contain the signed hexadecimal integer multiplying n^k a(n+j), starting at j=k=0. The leading polynomial has no nonnegative integer root. The [first 41 counts](certificates/independent_a264947_n1_80_exact.txt) therefore suffice to generate the sequence. The characteristic-zero bounds are **30 ≤ minimal order ≤ 41**. Appendix B proves the order-41 identity using only counts through a(52) and also gives an independent finite-window proof. The lower endpoint follows from the [Cartier certificate](code/independent/verify_cartier_order.py).
3. **Small recurrences for the actual sequence.** Even on a tail there is no nonzero polynomial recurrence with order and degree both at most 50, or with order at most 405 and degree at most 4. For any eventual integer recurrence, its top-degree shift symbol has 81 as a root; its coefficient height (maximum absolute integer coefficient) is at least 81.
4. **Common operators for arbitrary component states.** The monic LCLM of the original five inputs over ℚ(n) has order 406. Its primitive polynomial representative has degree between 7684 and 8420. Every integer common left multiple of order r has height greater than both 2^1037/√(r+1) and 2^1033, hence at least one coefficient needs 1034 bits for any order. This last bound uses factors belonging to the original common operator. The counting sequence has a proper right divisor of that operator as its minimal annihilator.

Appendix A gives two optional scalar formulas valid for every n ≥ 1. The order-406 formula uses signed cofactors with a fixed set of 406 columns. Its leading cofactor in the unscaled observation window has residue 103374096 at n=1000 modulo 134217689. The order-416 Gram formula has coefficient degrees at most 35,692,384. Both expanded characteristic-zero coefficient lists remain uncomputed.

## What is computer-assisted

- Four creative-telescoping certificates. They are exact rational-function identities over ℚ(t,…) or ℤ[t,z], not checked mod p or at sample points. They give the differential operators of types 4, 22 (order 6), 31 (order 16) and 211 (order 9). Integration by parts on a closed algebraic 3-cycle (Mellin lemma, paper §4) turns them into recurrences.
- Exact Ore left-multiple identities that compress types 4 and 22 to orders 5 and 12.
- Exact regeneration of the type-31 and type-211 recurrences from their operators.
- Exclusion minors mod 65521. The independent check extends the counting table through n=2654 by a regular observation window of rank 406 and tests both n=1 and n=4 as starting indices.
- The optional Gram construction is proved in Lean in generic form (`lean/P10_A264947/LinAlg.lean`). The new numerical exclusions and common-operator bounds have separate mathematical proofs and exact Python witnesses.

## Independent verification (reviewer, 2026-11-28)

- Own counting code: exact a(1..80) agree with all 80 OEIS b-file terms. Mod 1e9+7 they agree with the package table up to n = 124.
- a(n) mod p lies in the 405-dimensional span of the five component solution spaces for n ≤ 1000 (p = 1e9+7) and n ≤ 1480 (p = 65521). A one-unit perturbation of a single term is detected.
- Independent symbolic or numeric checks of: the partial-fraction formula, ∏b_i = −V²/(3 disc p), and the type-4 and type-31 Jacobians.
- Independent full-rank check of both exclusion matrices.
- All 18 package checkers replayed: PASS, about 10 minutes (see `code/README.md`).

## Reproduce

```
python code/replay_package.py --proofs --lower-bounds --diagnostics   # package checkers (about 10 min)
python code/independent/run_count.py 80                               # independent exact count
python code/independent/spantest.py 1000000007 1000                   # decomposition vs sequence
python code/independent/lb.py                                         # exclusion minors
python code/independent/verify_component_values.py
python code/independent/verify_drop_one.py
python code/independent/verify_no_small37.py
python code/independent/verify_sequence_rectangles.py
python code/independent/desingularize_period.py
python code/independent/expand_period_recurrence.py --type 31 --verify certificates/type31_balanced_mellin.json.gz
python code/independent/expand_period_recurrence.py --type 211 --verify certificates/type211_balanced_mellin.json.gz
cd .. && lake build P10_A264947                                       # Lean (about 9 min; two native_decide minors)
```

The paper also lists the common-operator replay commands in the repository's `work/p10_explicit` directory. The characteristic-zero rank certificate, one-prime LCLM verifier, Plücker degree bound, endpoint tests and Graeffe inequality are independent of the scalar recurrence verification.

## Computing a low-order recurrence for the actual count

The [standalone verifier ZIP](A264947-order41-certificate.zip) bundles the coefficient tables, the arithmetic checks, and the first counting values. An isolated replay of the short proof took 3 minutes 53 seconds. The archived integer table has SHA-256 `bc62af807ddb6b09e9b67d8d04f99116054e8730afbde09c01cde7a5fc5a7cd4`. The 28th-order operator for the sum of types 22 and 211 and the candidate have a common right factor of order 20. The first eight residual observations at n=4 have rank eight on the 28-dimensional state, as witnessed by a nonzero minor modulo 998244353. Their kernel is precisely the 20-dimensional solution space of the common factor. Exact zeros at n=4 through 11 identify the actual state; the counts through a(52) suffice. The remaining three components have separate characteristic-zero right-divisibility certificates.

From this solution directory run

~~~text
python code/independent/verify_actual41.py --short
~~~

For the independent finite-window proof run `python code/independent/verify_actual41.py`. It uses 1199 primes and the counting bound to recover all integer terms through 5650; only the prefix through 5148 is required. The modular discovery and older search boxes are documented in the [computation note](../../work/p10_explicit/ACTUAL_RECURRENCE.md).

## Coefficient-height search

In the order-662, degree-62 box, write $Y=XL_{31}$ and let bit height mean the bit length of the largest absolute integer coefficient. The 45-, 50- and 55-basis runs gave rigorous lower bounds of 878, 1054 and 1224 bits for compatible nonzero primitive candidates' $X$. The complete-space bound of 1505 bits concerns $Y$. If the rational rank is 59 and its reductions belong to the archived spaces, Bombieri–Vaaler's inequality gives log₂(covolume) at least 88,736 for the saturated $Y$ lattice and 72,157 for the saturated $X$ lattice. A single RREF row need not have the height of a typical Plücker coordinate. The conditional fixed-box upper bounds from `bound_fixed_box.py` are 1,676,081 bits for $Y$ and 1,675,725 for $X$; these do not distinguish heights of 1500 and 5000 bits.

The same 50 bases also yield adjacent-box subspaces by taking Ore shifts, or polynomial multiples, and imposing exact linear cancellation. `probe_shift_symbol.py` gives the following $X$-height lower bounds with 48 fitting and two held-out primes:

| Order, degree | Subspace rank | Projection dimension | Certified lower bound |
|---|---:|---:|---:|
| 669, 61 | 5 | 45 | 1606 bits |
| 679, 60 | 21 | 65 | 1290 bits |
| 659, 63 | 25 | 65 | 1198 bits |

No reduced row passed the complete symbol checks. These tests apply to the constructed subspaces. In the original box, `check_polynomial_quotient.py` rules out a polynomial left multiplier of $L_{22}$ or $L_4$ on the archived full space. The quotient by $L_{211}$ is integral, but `convolution_metric.py --target X211 --pattern "snap50/V_p*.npz" --dimension 117 --delta .60` proves that it requires at least 1503 bits for candidates compatible with the 50 bases.

For a genuine **existence upper bound** in a different box, `bound_integer_box.py` verifies lower-degree left multiples for types 4 and 22, then counts polynomial multiplier tuples for the four factors (type 211 absorbs 1111). Two tuples with identical three pairwise differences produce a common integer operator. At order ≤2250 and degree ≤192 this gives $h(X)\le1496,\ h(Y)\le2439$; at order ≤3000 and degree ≤300 it gives $h(X)\le1217,\ h(Y)\le2167$. The latter guarantees a shorter quotient than the current compatible box permits, at a cost of up to 903,301 expanded $Y$ coordinates. Order ≤4500 and degree ≤480 further reduce the existence upper bound for $X$ to 1051 bits.

The 55- and 60-basis search parameters use two holdouts and $k=80,96$ nonpivot coordinates, respectively. Their lattice dimensions are 139 and 155. Under the observed pivot profile their full-metric density transitions are 1231.58 and 1399.65 bits; these are heuristic detection scales. The 45-, 50- and 55-basis runs took about 95, 223 and 715 seconds, respectively; the 55-basis run yielded no candidate.

## Lean verification

Lean proves the five original component recurrences and their joint order-416 consequence for every positive index, starting from the definition of a balanced array. One admissible torus realizes all five periods. The proof verifies the regularity of the primitives and applies Stokes to the finite traces of the spectral roots.

The theorem `Actual41.actual_count_recurrence` proves the published order-41 formula for every positive index. A separate initial-window evaluation gives the identity at zero as well. Its proof verifies the first 52 literal counts, seven Ore right-factor identities, the rank and propagation argument, and both compact order-20 equations for the actual integrals. The computed sample rank equals Mathlib's matrix rank. The two published 1406-square exclusion certificates apply to the actual counts.

Build the library from `solutions/` with `lake build P10_A264947`. The [Lean audit](lean/AUDIT.md) lists the theorem names, finite computations and geometric steps.

## Prior art and attribution

- D-finiteness of the sequence and the open question: Kauers–Koutschan, arXiv:2303.02793.
- As of 2026-11-28 the OEIS entry lists no recurrence, and no earlier recurrence was found on arXiv, in the OEIS, or in recent OEIS-proof collections. A further search on 2026-12-01 found none either.
- The proofs and certificates were generated with AI assistance (GPT-6-Pro), in the package `oeis_10_14_continuation_2026-11-28`, and checked independently with Claude.

## Layout

`paper/main.tex`, `paper/main.pdf` · `code/` (package checkers, launcher, compatibility shim, independent scripts, Lean data generator) · `certificates/` (about 90 MB of JSON/TXT, `SHA256SUMS`) · `lean/` (Lean library, `AUDIT.md`).
