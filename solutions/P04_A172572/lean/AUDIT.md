# Lean audit: `P04_A172572` (OEIS A172572)

Build from `solutions/` with `lake build P04_A172572` (Lean v4.33.0, Mathlib v4.33.0).
The axiom report comes from `lake env lean P04_A172572/lean/PrintAxioms.lean`; its output is saved in `axioms_output.txt`.

## Files

| file | content |
|---|---|
| `P04_A172572/Hermite.lean` | Gaussian functional `L` on `ℚ[X]`, `L_ibp : L (X*f) = L f'` for all `f`, the polynomials `Q ε n`, `Q_deriv`, `Q_deriv_low`, the IBP relation `rel` for all `r a b` (paper Lemmas 4.1–4.3). `eps = -1`. |
| `P04_A172572/Defs.lean` | the literal count `a n` (a `Finset.card` over `Fin (3n) → Fin 6 → Fin 2`), `a_zero` (`decide`), `a_one` (`native_decide`), `cf n = (3n)!/(n!)^6`, `cf_succ`, the proved coefficient and Gaussian bridges `a_eq_coeff_esymm` and `a_eq_moment`, `I0_eq : I_0 = 5 n I_2`, `a_succ_eq`. |
| `P04_A172572/Certificate.lean` | **auto-generated** by `code/gen_lean_certificate.py -1 certificates/A172572.txt …` from the OEIS text. It contains the shift expansions; `transfer2/4/6` (Prop. 4.5, each row proved from `rel` instances by `linear_combination`); `scalar_cert` (Prop. 5.1, cleared form); `recurrence_rat` (all `n ≥ 1`, over `ℚ`); the exact values `I*_m` and `a_1 … a_4`; **`recurrence`** (Theorem 2.1, all `n ≥ 0`, over `ℤ`, literal OEIS form); and the executable `aRec` with `a_eq_aRec`. |
| `P04_A172572/EdgeCounts.lean` | The identity `a_eq_edgeSum` for every `N`, the residual-graph lemma, the Legendre carry bound `val_bound`, and the odd product modulo four. |
| `P04_A172572/UnitBlocks.lean` | Splitting factorials into prime powers and unit products, the exact scaled multinomial identity, and pairing units in blocks modulo the square of the block width. |
| `P04_A172572/CarryRefinement.lean`, `P04_A172572/UnitParity.lean` | The extra factor of two when the first carry is odd, and the congruence modulo four when it is even. |
| `P04_A172572/EdgeScaling.lean` | The valuation of unscaled edge vectors and the bijection between scaled vectors and the smaller edge vectors. |
| `P04_A172572/SuperCongruence.lean` | The termwise congruence and its sum for every prime power, giving `bala_two` and `bala_one`. The executable finite check is `bala_checked_aRec`. |
| `P04_A172572.lean` | root module: `main_recurrence`, `main_supercongruence`, `first_values` (`native_decide`). |

The derivative of the row polynomial is in `P04_A172572/Quadratic.lean`. Both six-column proofs use `../../SixColumns/lean/SixColumns.lean`.

## `native_decide` uses

| theorem | what it evaluates |
|---|---|
| `a_one` | the definition at `n = 1` (`2^18` binary matrices) |
| `edgeSum_one` | formula (1) at `N = 1` (`2^15` vectors) |
| `bala_checked_aRec` | both congruences for all `p, n, r` with `n p^r ≤ 60`, on `aRec` |
| `first_values` | `aRec 0 … aRec 10` against the OEIS terms |

## What the main theorems depend on

- `recurrence` proves Theorem 2.1 for every `n ≥ 0` from the original matrix count. The row polynomial is the elementary symmetric polynomial of degree two. Its diagonal coefficient and the Gaussian moment satisfy the same reduction on column degrees, proved in `SixColumns.diagonal`.
- `bala_checked` (Theorem 2.2 for all `n p^r ≤ 60`) depends on `a_eq_moment` (via `a_eq_aRec`) and on `native_decide`.
- `bala_one` and `bala_two` (Theorem 2.2 in general) follow from `a_eq_edgeSum` and `edgeSum_supercongruence`. The prime specialization uses the kernel proof `a_1` obtained from the moment system. Both general theorems use the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## `#print axioms` output

```
'P04_A172572.main_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.a_eq_coeff_esymm' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.a_eq_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.a_eq_edgeSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.recurrence_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.transfer2' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.scalar_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.L_ibp' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.rel' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.a_one' depends on axioms: [propext, Classical.choice, Quot.sound, a_one._native.native_decide.ax_1_1]
'P04_A172572.a_eq_aRec' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.edgeSum_supercongruence' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.edgeSum_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.unitBlock_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.two_extra_carry' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.val_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.oddProd_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.bala_checked_aRec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bala_checked_aRec._native.native_decide.ax_1_1]
'P04_A172572.bala_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 bala_checked_aRec._native.native_decide.ax_1_1]
'P04_A172572.bala_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.bala_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'P04_A172572.first_values' depends on axioms: [propext, first_values._native.native_decide.ax_1_1]
'P04_A172572.main_supercongruence' depends on axioms: [propext, Classical.choice, Quot.sound]
```
