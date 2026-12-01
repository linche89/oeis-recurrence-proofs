import P08_A215570.Defs
import P08_A215570.DeleteZeros

namespace P08

open Finset

private def countLetter {L : ℕ} (w : Fin L → Fin 5) (v : Fin 5) : ℕ :=
  (univ.filter (fun i => w i = v)).card

private def nonflat : Fin 4 → Fin 5 := ![0,1,3,4]

private noncomputable def nonflatDegrees (c : Fin 5 → ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => c (nonflat v))

private theorem mark_product (c : Fin 5 → ℕ) :
    ∏ v : Fin 5, fiveMark v ^ c v =
      Polynomial.C (MvPolynomial.monomial (nonflatDegrees c) 1) * Polynomial.X ^ c 2 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    (nonflatDegrees c).prod_fintype _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_succ, fiveMark, nonflatDegrees, nonflat]
  ring

private theorem counts_iff {n : ℕ} (c : Fin 5 → ℕ) :
    (∀ v, c v = n) ↔ c 2 = n ∧ nonflatDegrees c =
      Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n) := by
  simp only [nonflatDegrees, EmbeddingLike.apply_eq_iff_eq, funext_iff]
  constructor
  · intro h
    exact ⟨h 2, fun v => h _⟩
  · rintro ⟨h2, h⟩ v
    fin_cases v
    · exact h 0
    · exact h 1
    · exact h2
    · exact h 2
    · exact h 3

private theorem height_as_prefix {L : ℕ} (w : Fin L → Fin 5) (j : ℕ) (hj : j ≤ L) :
    WeightedWalk.height step5 w j = 3*(j : ℤ) -
      ((∑ i ∈ univ.filter (fun i : Fin L => i.val < j), ((w i).val+1) : ℕ) : ℤ) := by
  have e (v : Fin 5) : step5 v = 3 - ((v : ℤ)+1) := by unfold step5; ring
  simp only [WeightedWalk.height, e, sum_sub_distrib, sum_const, nsmul_eq_mul,
    Fin.card_filter_val_lt, min_eq_right hj, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
  ring

private theorem ballot_iff (n : ℕ) (w : Fin (5*n) → Fin 5) :
    IsBallot n w ↔ WeightedWalk.valid step5 w 0 ∧ ∀ v, countLetter w v = n := by
  change (_ ∧ _) ↔ _
  constructor
  · rintro ⟨hc, hp⟩
    refine ⟨⟨fun j => ?_, ?_⟩, hc⟩
    · rw [height_as_prefix w j (by omega)]
      exact sub_nonneg.mpr (by exact_mod_cast hp j)
    · rw [WeightedWalk.final_height]; simp_rw [hc, ← mul_sum]
      have hs : ∑ v : Fin 5, step5 v = 0 := by decide
      rw [hs, mul_zero]
  · rintro ⟨⟨hp, _⟩, hc⟩
    refine ⟨hc, fun j => ?_⟩
    have e := hp j
    rw [height_as_prefix w j (by omega)] at e
    exact_mod_cast sub_nonneg.mp e

/-- The outer coefficient counts flat steps. The four inner variables count the
nonzero steps in the original order 2, 1, -1, -2. -/
theorem a_eq_fiveStepCoeff (n : ℕ) :
    a n = MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n))
      ((fiveStepLayer (5*n) 0).coeff n) := by
  classical
  unfold fiveStepLayer
  rw [← WeightedWalk.enumerate_eq_layer]
  unfold WeightedWalk.enumerate a
  simp only [card_filter, sum_filter, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  refine sum_congr rfl (fun w _ => ?_)
  have hm : (∏ i, fiveMark (w i)) =
      Polynomial.C (MvPolynomial.monomial (nonflatDegrees (countLetter w)) 1) *
      Polynomial.X ^ countLetter w 2 :=
    (WeightedWalk.prod_by_letter w fiveMark).trans (mark_product (countLetter w))
  simp only [hm, ballot_iff, counts_iff]
  clear hm
  by_cases hv : WeightedWalk.valid step5 w 0
  · by_cases h2 : countLetter w 2 = n
    · simp [hv, h2, MvPolynomial.coeff_monomial]
    · simp [hv, h2, Ne.symm h2]
  · simp [hv]

/-- Removing the flat steps leaves a nonnegative four-step excursion. The
binomial coefficient chooses the flat positions among the original 5n steps. -/
theorem a_eq_fourStepCoeff (n : ℕ) :
    a n = (5*n).choose n *
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n))
        (fourStepLayer (4*n) 0) := by
  rw [a_eq_fiveStepCoeff, fiveStepLayer_coeff, show 5*n-n = 4*n by omega]
  change MvPolynomial.coeff _ (MvPolynomial.C ((5*n).choose n) * _) = _
  rw [MvPolynomial.coeff_C_mul]

end P08
