# Lean audit: `P08_A215570`

Build from `solutions/` with `lake build P08_A215570`.

Modules:
- `Defs`: the definition of `a`, the DP, the closed form and both operators.
- `Certificate`: the cleared identities (8), proved by `ring`.
- `Telescoping` proves the two shift formulas on their integer support and the finite-sum boundary identity.
- `KernelCertificate` verifies both top-shift forms of the Gosper certificates by `field_simp` and `ring`.
- `Numerics` checks the four base cases by kernel reduction and evaluates the numerical cross-checks.
- `Positive` defines the finite sum `posA`. `Mobius` proves its linear fractional change of variables by applying the coefficient map to each monomial.
- `Residue` evaluates the resulting monomial residues. `Legendre` proves the two polynomial expansions, and `LegendreSum` converts the transformed coefficient to the two terminating sums.
- `BallotWalk` and `WalkLayers` count valid marked paths and choose the positions of their flat steps.
- `Excursion` and `HeightSeries` derive the algebraic equation for the height-zero generating series from the four-step length recurrence. `Lagrange` proves the coefficient formula for its univariate reversion.
- `MarkedDiagonal` takes the diagonal in the four step variables. The factor (b+ac)(c+db) forces the two binomial choices to agree, yielding the squared binomial in `posA`. `BinomialKernel` supplies the final univariate coefficient.
- `Main` combines these results with the two terminating sums and the telescoping certificate.

## Main theorem

```lean
theorem P08.main (n : ℕ) : rawRec (fun m => (a m : ℚ)) n = 0
```

Here `rawRec f n = Σ_{k<4} c k n * f (n+k)`, and the `c k` are exactly the four degree-15 coefficients of the conjectured OEIS/KK23 recurrence.
`a n` is defined directly from the OEIS text: it is the number of maps `w : Fin (5n) → Fin 5` such that each value occurs `n` times and every prefix of length `j` has letter sum `Σ (w i + 1) ≤ 3j`.

## Positive formula for the original count

`a_eq_fourStepCoeff` removes the flat steps. `height_zero_lagrange` extracts the length coefficient of the actual four-step paths using a formal univariate inversion identity. `MarkedDiagonal.extract_phi_posA` evaluates the coefficient with exactly n occurrences of each remaining step. Together these prove `ballot_eq_posA` and `bridge_kernel_lagrange` for every n, including zero.

Numerical cross-checks evaluated by `native_decide` include the following.
- `posA_eq_closedA_small`: `posA = closedA` for n ≤ 50.
- `closedA_matches_bfile`: `closedA` equals the full OEIS b-file, n ≤ 50.
- `a_one` together with `dp_matches_bfile`: the definition, the DP and the b-file agree.

## Fully proved parts

- `legendre_residue` identifies the positive finite sum with the hypergeometric expression for every n. Its proof tracks coefficients at each substitution, including the normalization factors, and checks the zero-width case directly.

- `certZero_eq_zero` and `certHalf_eq_zero`: the identities (8) for α = 0 and α = 1/2, after clearing denominators, for all `n j : ℚ`. Proved by `ring`; the kernel checks them, so there is no `native_decide` here.
- `conv`, `F_shift`, `rawRec_closedA`: the conversion between the normalised operator `L = Σ p_k S^k` and the raw operator.
  - It includes the factorial algebra `(5(n+k))! = (5n)! Π(5n+t)` and similar, and the four polynomial identities (`field_simp` + `ring`).
  - Statement: `rawRec closedA n = K n * normRec u n`.
- `supportedT_down` and `supportedT_right` give the two shift identities for the zero-extended summand. `normRec_sigma_of_certificate` factors every summand against the top shift `T(n+3,j)` and sums the local differences. At the lower endpoint the flux contains a factor `j`. At the upper endpoint the summand lies outside its support.
- `normRec_sigma_certified` applies the two pole-free certificates on this whole range. The inputs are the same integer polynomials `W0` and `Whalf` as in the paper. The file generator is `code/independent/gen_lean_top_shift.py`. Lean checks the resulting identities and each denominator's nonvanishing.
- `normRec_u` gives `L u = 0` for every n. At indices below four Lean checks the base cases via `decide +kernel`. `rawRec_closedA_eq_zero` proves the order-three recurrence for the explicit two-sum formula for every n.

## `native_decide` uses

| Theorem | Content | Used by `main`? |
|---|---|---|
| `a_zero`, `a_one` | `a 0 = 1`, `a 1 = 35`, from the definition (5^5 = 3125 maps) | no |
| `dp_matches_bfile` | the DP equals the b-file for n ≤ 20 | no |
| `closedA_matches_bfile` | the closed form (7) equals the b-file for n ≤ 50 | no |
| `rec_on_bfile` | the recurrence on the b-file values for n ≤ 47 | no |
| `rec_on_closedA` | the recurrence on the closed form for n ≤ 60 | no |
| `posA_eq_closedA_small` | (5) = (7) for n ≤ 50 | no |
| `normRec_sigma_numeric` | `L σ_α = 0` for 4 ≤ n < 60 | no |

## Axiom audit

Run `lake env lean P08_A215570/lean/PrintAxioms.lean` from `solutions/`.

```text
'P08.a_eq_fourStepCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'P08.height_zero_lagrange' depends on axioms: [propext, Classical.choice, Quot.sound]
'P08.lagrange_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'P08.MarkedDiagonal.extract_phi_posA' depends on axioms: [propext, Classical.choice, Quot.sound]
'P08.ballot_eq_posA' depends on axioms: [propext, Classical.choice, Quot.sound]
'P08.bridge_kernel_lagrange' depends on axioms: [propext, Classical.choice, Quot.sound]
'P08.legendre_residue' depends on axioms: [propext, Classical.choice, Quot.sound]
'P08.rawRec_closedA_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'P08.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'P08.a_one' depends on axioms: [propext, Classical.choice, Quot.sound, P08.a_one._native.native_decide.ax_1_1]
```
