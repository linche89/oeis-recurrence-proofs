import P09_A215562.Defs
import WeightedWalk

/-!
# Weighted nonnegative walks for A215562

A word contributes its letter-count monomial at its final height if every prefix
stays nonnegative. The diagonal coefficient at height zero counts the original
ballot words for every multiplicity.
-/

namespace P09

open Finset

/-- The four letters, in their original order, have steps 3, 1, −1 and −3. -/
def stepHeight (v : Fin 4) : ℤ := 5 - 2 * ((v : ℤ) + 1)

/-- Height after the first `j` letters, including the empty prefix. -/
def walkHeight {L : ℕ} (w : Fin L → Fin 4) (j : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun i : Fin L => i.val < j), stepHeight (w i)

private theorem walkHeight_eq {L : ℕ} (w : Fin L → Fin 4) (j : ℕ) (hj : j ≤ L) :
    walkHeight w j = 5 * (j : ℤ) -
      2 * ((∑ i ∈ univ.filter (fun i : Fin L => i.val < j), ((w i).val + 1) : ℕ) : ℤ) := by
  simp only [walkHeight, stepHeight, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    Fin.card_filter_val_lt, min_eq_right hj, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
  ring

private theorem finalHeight_of_counts {L : ℕ} (w : Fin L → Fin 4) (n : ℕ)
    (h : ∀ v, (univ.filter (fun i => w i = v)).card = n) : walkHeight w L = 0 := by
  simp [walkHeight]
  rw [← sum_fiberwise univ w]
  have fiber (v : Fin 4) : ∑ i ∈ univ.filter (fun i => w i = v), stepHeight (w i) =
      (n : ℤ) * stepHeight v := by
    calc
      _ = ∑ _i ∈ univ.filter (fun i => w i = v), stepHeight v :=
        sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      _ = _ := by simp [h]
  simp_rw [fiber]
  rw [← mul_sum]
  have hs : ∑ v : Fin 4, stepHeight v = 0 := by decide
  rw [hs, mul_zero]

/-- Exponents of the four letter weights in a word. -/
noncomputable def letterDegrees {L : ℕ} (w : Fin L → Fin 4) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => (univ.filter (fun i => w i = v)).card)

/-- The polynomial at fixed length and terminal height. Its four variables mark letters. -/
noncomputable def walkPolynomial (L : ℕ) (h : ℤ) : MvPolynomial (Fin 4) ℕ := by
  classical
  exact ∑ w ∈ univ.filter (fun w : Fin L → Fin 4 =>
    (∀ j : Fin (L + 1), 0 ≤ walkHeight w j) ∧ walkHeight w L = h),
    MvPolynomial.monomial (letterDegrees w) 1

/-- The diagonal of the height-zero walk enumerator gives the OEIS count. -/
theorem a_eq_walkCoeff (n : ℕ) :
    a n = MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n))
      (walkPolynomial (4 * n) 0) := by
  classical
  simp only [walkPolynomial, letterDegrees, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    EmbeddingLike.apply_eq_iff_eq, ← Finset.card_filter]
  unfold a
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, IsBallot, funext_iff]
  constructor
  · rintro ⟨hc, hp⟩
    refine ⟨⟨?_, finalHeight_of_counts w n hc⟩, hc⟩
    intro j
    rw [walkHeight_eq w j (by omega)]
    exact sub_nonneg.mpr (by exact_mod_cast hp j)
  · rintro ⟨⟨hp, _⟩, hc⟩
    refine ⟨hc, fun j => ?_⟩
    have e := hp j
    rw [walkHeight_eq w j (by omega)] at e
    exact_mod_cast sub_nonneg.mp e

private theorem walkPolynomial_eq_enumerate (L : ℕ) (h : ℤ) :
    walkPolynomial L h = WeightedWalk.enumerate stepHeight MvPolynomial.X L h := by
  classical
  unfold walkPolynomial WeightedWalk.enumerate
  apply sum_congr
  · ext w
    simp [WeightedWalk.valid, WeightedWalk.height, walkHeight]
  intro w _
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    (letterDegrees w).prod_fintype _ (fun _ => pow_zero _), WeightedWalk.prod_by_letter]
  rfl

/-- Appending the last letter gives the coefficientwise weighted kernel recurrence. -/
theorem walkPolynomial_succ (L : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    walkPolynomial (L+1) h =
      ∑ v : Fin 4, walkPolynomial L (h - stepHeight v) * MvPolynomial.X v := by
  simp only [walkPolynomial_eq_enumerate, WeightedWalk.enumerate_succ _ _ L h hh]

theorem walkPolynomial_zero (h : ℤ) :
    walkPolynomial 0 h = if h = 0 then 1 else 0 := by
  rw [walkPolynomial_eq_enumerate, WeightedWalk.enumerate_zero]

theorem walkPolynomial_neg (L : ℕ) (h : ℤ) (hh : h < 0) : walkPolynomial L h = 0 := by
  rw [walkPolynomial_eq_enumerate, WeightedWalk.enumerate_neg _ _ _ _ hh]

/-- The weighted kernel indexed by length and final height. -/
noncomputable def kernelLayer : ℕ → ℤ → MvPolynomial (Fin 4) ℕ :=
  WeightedWalk.layer stepHeight MvPolynomial.X

theorem walkPolynomial_eq_kernelLayer (L : ℕ) (h : ℤ) :
    walkPolynomial L h = kernelLayer L h :=
  (walkPolynomial_eq_enumerate L h).trans (WeightedWalk.enumerate_eq_layer _ _ L h)

/-- Finite-length coefficient extraction in the weighted walk kernel, for every `n`. -/
theorem a_eq_kernelCoeff (n : ℕ) :
    a n = MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n))
      (kernelLayer (4 * n) 0) := by
  rw [a_eq_walkCoeff, walkPolynomial_eq_kernelLayer]

end P09
