import P04_A172572.Hermite
import P04_A172572.Quadratic
import SixColumns
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Finsupp.Multiset

/-!
# A172572: the counting function and the Gaussian bridge

`a n` is the number of `3n × 6` arrays with entries in `{0,1}`, row sums `2` and
column sums `n` (OEIS A172572, extended by `a 0 = 1`).
-/

open Polynomial

namespace P04_A172572

/-- OEIS A172572: number of `3n × 6` `0..1` arrays with all row sums `2` and all column sums `n`. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun M : Fin (3 * n) → Fin 6 → Fin 2 =>
    (∀ i, ∑ j, (M i j : ℕ) = 2) ∧ (∀ j, ∑ i, (M i j : ℕ) = n))).card

/-- The empty array. -/
theorem a_zero : a 0 = 1 := by decide

section Counting
open Finset MvPolynomial

private abbrev ColumnPair := ↥(powersetCard 2 (univ : Finset (Fin 6)))

private def pairRow (s : ColumnPair) (j : Fin 6) : Fin 2 :=
  if j ∈ s.1 then 1 else 0

private theorem pairRow_val : ∀ (s : ColumnPair) (j : Fin 6),
    (pairRow s j : ℕ) = s.1.val.toFinsupp j := by decide

private theorem pairRow_sum : ∀ s : ColumnPair, (∑ j, (pairRow s j : ℕ)) = 2 := by decide

private theorem pairRow_inj : ∀ s t : ColumnPair, pairRow s = pairRow t → s = t := by decide

private theorem pairRow_covers : ∀ r : Fin 6 → Fin 2, (∑ j, (r j : ℕ)) = 2 →
    ∃ s : ColumnPair, pairRow s = r := by decide

private theorem esymm_pair_sum : esymm (Fin 6) ℚ 2 =
    ∑ s : ColumnPair, monomial s.1.val.toFinsupp (1 : ℚ) := by
  classical
  rw [esymm, ← sum_attach, attach_eq_univ]
  refine sum_congr rfl fun s _ => ?_
  change (s.1.val.map (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℚ)).prod = _
  rw [prod_multiset_map_count, monomial_eq, map_one, one_mul]
  rfl

/-- Each binary row chooses a two-element subset of the six columns.
The diagonal coefficient selects precisely the arrays whose column sums are `n`. -/
theorem a_eq_coeff_esymm (n : ℕ) :
    (a n : ℚ) = MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 6 => n))
      (esymm (Fin 6) ℚ 2 ^ (3 * n)) := by
  classical
  simp only [esymm_pair_sum, sum_pow', Fintype.piFinset_univ,
    ← monomial_sum_one, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [← sum_filter, sum_const, Nat.smul_one_eq_cast]
  congr 1
  symm
  unfold a
  apply card_bij (fun w _ i => pairRow (w i))
  · intro w hw
    have he := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _, fun i => pairRow_sum _, fun j => ?_⟩
    simpa only [pairRow_val, Finsupp.finsetSum_apply, Finsupp.coe_equivFunOnFinite_symm]
      using DFunLike.congr_fun he j
  · intro w _ t _ h
    exact funext fun i => pairRow_inj _ _ (congrFun h i)
  · intro M hM
    obtain ⟨hr, hc⟩ := (mem_filter.mp hM).2
    choose w hw using fun i => pairRow_covers (M i) (hr i)
    refine ⟨w, mem_filter.mpr ⟨mem_univ _, ?_⟩, funext hw⟩
    ext j
    change (∑ i, (w i).1.val.toFinsupp) j = n
    simpa only [Finsupp.finsetSum_apply, ← pairRow_val, hw] using hc j

end Counting

/-- `a 1 = 90`, by exhaustive enumeration of all `2^18` binary `3 × 6` arrays. -/
theorem a_one : a 1 = 90 := by native_decide

/-- The normalising factor `(3n)!/(n!)^6`. -/
def cf (n : ℕ) : ℚ := ((3 * n).factorial : ℚ) / ((n.factorial : ℚ) ^ 6)

theorem cf_succ (k : ℕ) :
    cf (k + 1) * ((k : ℚ) + 1) ^ 6 = cf k * ((3 * (k : ℚ) + 1) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 3)) := by
  unfold cf
  have h3 : 3 * (k + 1) = 3 * k + 2 + 1 := by ring
  rw [h3, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private noncomputable def gaussianSystem : SixColumns.GaussianSystem where
  ε := eps
  Q := Q eps
  L := L
  Q_zero := rfl
  Q_next k := by
    cases k with
    | zero => simp [Q]
    | succ k => simp [Q_succ_succ]
  Q_derivative k := by
    cases k with
    | zero => simp [Q]
    | succ k => simpa using Q_deriv eps k
  L_one := by simpa [gm] using L_monomial 0 1
  L_ibp := L_ibp

/-- The Gaussian bridge for A172572. The row polynomial and Gaussian moments
satisfy the same recurrence on their column degrees. -/
theorem a_eq_moment (n : ℕ) : (a n : ℚ) = cf n * L (Q eps n ^ 6) := by
  rw [a_eq_coeff_esymm]
  exact SixColumns.diagonal gaussianSystem _ (fun i => by
    simpa [gaussianSystem, eps, sub_eq_add_neg] using pderiv_esymm_two i) n

/-- `I_k(n) = L(Q_n^{6-k} Q_{n-1}^k)` with `n = m+1`. -/
noncomputable def I2 (m : ℕ) : ℚ := mom eps m 0 4 2
noncomputable def I4 (m : ℕ) : ℚ := mom eps m 0 2 4
noncomputable def I6 (m : ℕ) : ℚ := mom eps m 0 0 6

lemma L_Q_pow_six (k : ℕ) : L (Q eps (k + 1) ^ 6) = mom eps k 0 6 0 := by
  simp [mom]

/-- `I_0 = 5 n I_2` (integration by parts at `r = 0`, `k = 1`). -/
lemma I0_eq (k : ℕ) : mom eps k 0 6 0 = 5 * ((k : ℚ) + 1) * mom eps k 0 4 2 := by
  have h := rel eps eps_sq k 0 5 1
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, eps] at h ⊢
  linear_combination h

theorem a_succ_eq (k : ℕ) :
    (a (k + 1) : ℚ) = cf (k + 1) * (5 * ((k : ℚ) + 1) * I2 k) := by
  rw [a_eq_moment, L_Q_pow_six, I0_eq, I2]

end P04_A172572
