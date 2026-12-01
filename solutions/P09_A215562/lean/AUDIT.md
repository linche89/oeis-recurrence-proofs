# Lean audit: `P09_A215562`

Build from `solutions/` with `lake build P09_A215562`. With Mathlib already built this takes about 3 min; `Numerics.lean` alone takes about 100 s.

## Modules

| Module | Content |
|---|---|
| `PolyCert` | Verified dense polynomial arithmetic: univariate `P1 = List ℚ` and bivariate `P2 = List P1`. It provides `add`, `mul`, `comp` (x ↦ x+k), `shiftL` and `shiftN`, each with an evaluation lemma, and `eval_of_isZero` (if all coefficients are 0, the value is 0 everywhere). |
| `Data` | Certificate data, generated from the package JSON files by `code/independent/gen_lean_data.py`. For the half component, `D`, `X` and `N` are scaled by 256 so that all coefficients are integers. |
| `Certificates` | The `native_decide` checks of the cleared identities, transported to statements `∀ n l : ℚ`. |
| `Defs` | The definition of `a`; the DP; the single sum `S`; the components `U`, `s0`, `sh`, `u`; `opApply`, `rawRec` and `normRec`. |
| `Shifts` | Factorial identities for the zero-extended summand, including its support boundary. |
| `ShiftCertificate` | Clears the one-step ratios in the certificate using their actual factors and proves denominator regularity on the summation range. |
| `FiniteTelescoping`, `Components` | Sums the local difference and applies it to both components. |
| `Walk` | `a_eq_kernelCoeff` identifies the original count with the diagonal coefficient of the four-variable weighted walk recurrence for every n. Appending a letter proves the recurrence, including the height-zero boundary. |
| `Numerics` | Numerical checks. |
| `Main` | Assembly of the main theorems. |

## Main theorems

```lean
theorem P09.main (n : ℕ) : rawRec (fun m => (a m : ℚ)) n = 0      -- order 7, degree 63, all n ≥ 0
theorem P09.single_sum (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = S n     -- formula (16)
theorem P09.r7_pos (n : ℕ) : 0 < Raw.r7.eval (n : ℚ)              -- leading coefficient positive
```

Here `a n` is the number of maps `w : Fin (4n) → Fin 4` in which each value occurs `n` times and every prefix of length `j` satisfies `2 Σ (w i + 1) ≤ 5j`.

## Proof of the counting identities

The four-variable height recurrence produces a cubic factorization of the walk kernel. Its coefficient identities give the implicit excursion equation. Length reversion and two applications of Lagrange inversion give the diagonal of the defining ballot words. A finite reindexing supplies the factorial factor in the positive sum. The collapse to a single sum uses a constant-term identity for the row polynomial and Euler's transformation of the binomial-square series.

The two named counting theorems and the two component telescoping theorems have proofs at every stated index. The auxiliary array DP remains a numerical cross-check.

## Proved without `sorry` (modulo `native_decide`)

- `creative_telescoping_zero` and `creative_telescoping_half` apply the Gosper identity to the finite support. Both boundary terms vanish. `normRec_u` holds for every nonnegative index.
- `a_eq_kernelCoeff` and `walkPolynomial_succ` use ordinary Lean proofs.
- `zero_gosper`, `half_gosper`, `zero_ratio`, `half_ratio`, `zero_shift`, `half_shift`: identities (20)–(22) after clearing denominators, for all `n l : ℚ`.
- `ore_step_zero`, `ore_step_half`, `normRec_u`: from `P s0 = 0` and `Q sh = 0` for all n, derive `L u = 0` for all n. The proof uses
  - the coefficientwise Ore identity (`Ore.checkAll_true`), transported via `oreCoeff_eval`;
  - a `linear_combination` regrouping;
  - `C(n) > 0` for n ≥ 0 (`Cd_pos`, from positive coefficients).
- `S_eq_u`: `S n = (4n)!/n!^4 · u n` (`field_simp` + `ring`).
- `rawRec_a`: `rawRec a n = (4n)!/n!^4 · (Mnum/Mden)(n) · normRec u n`. It uses the factorial lemma `fact_add`, `eval_prodLin`, and the conversion identities (`Raw.convCheck_true`).
- `main` combines `rawRec_a` with `normRec_u`.

## `native_decide` uses

| Theorem | Content | Used by `main` |
|---|---|---|
| `Zero.e20_check`, `Zero.e21_check`, `Zero.e22_check`, and the same three for `Half` | cleared certificate identities (all coefficients zero) | passed to the telescoping wrappers; the factored shift checks and Gosper identities prove the component recurrences |
| `Zero.e20den_check`, `Half.e20den_check` | `G = cDen_j · cMul_j` | no (documentation of the cofactors) |
| `Telescope.zeroIdentities`, `Telescope.halfIdentities` | New denominator-cleared component identities for the one-step shift factors of `supportedV` | yes |
| `Ore.checkAll_true` | 16 coefficient identities of `A_*P = B_*Q = C L` | yes |
| `Ore.Cd_coeffs_pos`, `Cd_pos` | `C` has positive coefficients and `C ≠ []` | yes |
| `Raw.convCheck_true`, `Mden_pos`, `rawRec_a` (list lengths) | the conversion identities, `Mden` positive, lengths equal to 8 | yes |
| `Raw.r7_coeffs_pos`, `r7_pos` | leading coefficient positive | `r7_pos` only |
| `a_zero` | `a 0 = 1` from the definition | yes (case m = 0 of `a_eq_u`) |
| `comp_small` | component recurrences at n ≤ 4 (zero component) and n ≤ 5 (half component) | yes |
| `a_one`, `a_two` | `a 1 = 7`, `a 2 = 403` from the definition (4^8 maps) | no |
| `dp_matches_bfile`, `S_matches_bfile`, `rec_on_bfile`, `rec_on_S`, `comp_numeric`, `posA_eq_S_small` | numerics | no |

Negative controls were run in a scratch file. Perturbing the half-component certificate makes the `native_decide` check fail: (i) subtracting `[[1]]` from `e22`, and (ii) using `shiftL X 2` in place of `shiftL X 1`.

## `#print axioms` output

```
'P09.a_eq_kernelCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'P09.main' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 P09.Cd_pos._native.native_decide.ax_1_1,
 P09.Mden_pos._native.native_decide.ax_1_1,
 P09.Mden_pos._native.native_decide.ax_1_2,
 P09.a_zero._native.native_decide.ax_1_1,
 P09.comp_small._native.native_decide.ax_1_1,
 P09.rawRec_a._native.native_decide.ax_1_1,
 P09.rawRec_a._native.native_decide.ax_1_2,
 P09.Half.e20_check._native.native_decide.ax_1_1,
 P09.Half.e21_check._native.native_decide.ax_1_1,
 P09.Half.e22_check._native.native_decide.ax_1_1,
 P09.Ore.Cd_coeffs_pos._native.native_decide.ax_1_1,
 P09.Ore.checkAll_true._native.native_decide.ax_1_1,
 P09.Raw.convCheck_true._native.native_decide.ax_1_1,
 P09.Telescope.halfIdentities._native.native_decide.ax_1_1,
 P09.Telescope.halfIdentities._native.native_decide.ax_1_2,
 P09.Telescope.zeroIdentities._native.native_decide.ax_1_1,
 P09.Telescope.zeroIdentities._native.native_decide.ax_1_2,
 P09.Zero.e20_check._native.native_decide.ax_1_1,
 P09.Zero.e21_check._native.native_decide.ax_1_1,
 P09.Zero.e22_check._native.native_decide.ax_1_1]
'P09.single_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'P09.normRec_u' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 P09.Cd_pos._native.native_decide.ax_1_1,
 P09.comp_small._native.native_decide.ax_1_1,
 P09.Half.e20_check._native.native_decide.ax_1_1,
 P09.Half.e21_check._native.native_decide.ax_1_1,
 P09.Half.e22_check._native.native_decide.ax_1_1,
 P09.Ore.Cd_coeffs_pos._native.native_decide.ax_1_1,
 P09.Ore.checkAll_true._native.native_decide.ax_1_1,
 P09.Telescope.halfIdentities._native.native_decide.ax_1_1,
 P09.Telescope.halfIdentities._native.native_decide.ax_1_2,
 P09.Telescope.zeroIdentities._native.native_decide.ax_1_1,
 P09.Telescope.zeroIdentities._native.native_decide.ax_1_2,
 P09.Zero.e20_check._native.native_decide.ax_1_1,
 P09.Zero.e21_check._native.native_decide.ax_1_1,
 P09.Zero.e22_check._native.native_decide.ax_1_1]
'P09.a_two' depends on axioms: [propext, Classical.choice, Quot.sound, P09.a_two._native.native_decide.ax_1_1]
'P09.r7_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 P09.r7_pos._native.native_decide.ax_1_1,
 P09.Raw.r7_coeffs_pos._native.native_decide.ax_1_1]
'P09.half_gosper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 P09.Half.e22_check._native.native_decide.ax_1_1]
```
