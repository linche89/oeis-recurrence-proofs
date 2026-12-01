import P08_A215570.WalkLayers

namespace P08
open Finset Polynomial

private abbrev A := MvPolynomial (Fin 4) ℕ

/-- Choosing the positions of the z flat steps preserves the heights at all nonflat steps. -/
theorem fiveStepLayer_coeff (L z : ℕ) (h : ℤ) :
    (fiveStepLayer L h).coeff z =
      (L.choose z : MvPolynomial (Fin 4) ℕ) * fourStepLayer (L-z) h := by
  induction L generalizing z h with
  | zero =>
    rw [fiveStepLayer_zero, Nat.zero_sub, fourStepLayer_zero]
    by_cases hh : h=0 <;> cases z <;> simp [hh, Polynomial.coeff_one]
  | succ L ih =>
    by_cases hh : h < 0
    · rw [fiveStepLayer_neg _ _ hh, fourStepLayer_neg _ _ hh]
      simp
    have h0 : 0 ≤ h := le_of_not_gt hh
    rw [fiveStepLayer_succ _ _ h0, coeff_add, finsetSum_coeff]
    cases z with
    | zero =>
      simp only [coeff_mul_C, ih, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        coeff_mul_X_zero, add_zero]
      exact (fourStepLayer_succ _ _ h0).symm
    | succ z =>
      simp only [coeff_mul_C, coeff_mul_X, ih, Nat.choose_succ_succ, Nat.cast_add,
        Nat.succ_sub_succ_eq_sub, add_mul]
      by_cases hz : z < L
      · have eq : L-z = (L-(z+1))+1 := by omega
        have hsum : (∑ v : Fin 4, ((L.choose (z+1) : A) *
            fourStepLayer (L-(z+1)) (h-step4 v)) * MvPolynomial.X v) =
            (L.choose (z+1) : A) * fourStepLayer (L-z) h := by
          rw [eq, fourStepLayer_succ _ _ h0, Finset.mul_sum]
          exact sum_congr rfl fun _ _ => mul_assoc _ _ _
        rw [hsum]
        abel
      · simp [Nat.choose_eq_zero_of_lt (show L < z+1 by omega)]

end P08
