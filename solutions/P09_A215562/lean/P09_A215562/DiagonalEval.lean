import Mathlib.RingTheory.PowerSeries.Substitution

/-! Substituting an inner power series for the outer variable of an iterated
power series. Evaluating both variables at X sums finite coefficient diagonals. -/
namespace P09
open PowerSeries Finset
open scoped MvPowerSeries.WithPiTopology

variable {R : Type*} [CommRing R]

/-- Evaluate the outer variable at w while fixing the inner coefficient ring. -/
noncomputable def evalAt (w : PowerSeries R) (hw : w.constantCoeff = 0) :
    PowerSeries (PowerSeries R) →+* PowerSeries R := by
  letI : UniformSpace R := ⊥
  letI : DiscreteUniformity R := ⟨rfl⟩
  exact eval₂Hom (φ := RingHom.id _) continuous_id (HasSubst.of_constantCoeff_zero hw).hasEval

@[simp] theorem evalAt_C (w : PowerSeries R) (hw : w.constantCoeff = 0) (s : PowerSeries R) :
    evalAt w hw (C s) = s := by
  letI : UniformSpace R := ⊥
  letI : DiscreteUniformity R := ⟨rfl⟩
  unfold evalAt
  rw [coe_eval₂Hom, eval₂_C]
  rfl

@[simp] theorem evalAt_X (w : PowerSeries R) (hw : w.constantCoeff = 0) :
    evalAt w hw X = w := by
  letI : UniformSpace R := ⊥
  letI : DiscreteUniformity R := ⟨rfl⟩
  unfold evalAt
  rw [coe_eval₂Hom, eval₂_X]

theorem evalAt_innerX_coeff (F : PowerSeries (PowerSeries R)) (L : ℕ) :
    coeff L (evalAt X (by simp) F) = ∑ i ∈ range (L+1), coeff (L-i) (coeff i F) := by
  induction L generalizing F with
  | zero =>
    conv_lhs => rw [eq_X_mul_shift_add_const F]
    simp [coeff_zero_eq_constantCoeff]
  | succ L ih =>
    let tail := mk (fun i => coeff (i+1) F)
    have he : F = X*tail + C (constantCoeff F) := eq_X_mul_shift_add_const F
    conv_lhs => rw [he]
    rw [map_add, map_mul, evalAt_X, evalAt_C, map_add, coeff_succ_X_mul, ih]
    conv_rhs => rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero, tail, coeff_mk, coeff_zero_eq_constantCoeff]

end P09
