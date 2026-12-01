import P10_A264947.RegularSpectrum
import P10_A264947.SeparatedRadii
import P10_A264947.RationalPeriods

/-! The five spectral sequences are integrals of their actual summands on a
three-dimensional torus. The fully mixed summand gives a geometric sequence. -/

namespace P10_A264947.TorusComponents
open Finset MeasureTheory RowSpectrum RegularSpectrum

/-- The simple-root condition at every point of the torus. -/
def IsRegular (r : Fin 4 → ℂ) : Prop :=
  ∀ θ : Phase, disc (e2 (torusWeights r θ)) (e3 (torusWeights r θ)) ≠ 0

theorem base_regular : IsRegular baseRadii := fun θ => baseRadii_discriminant θ

private theorem e4_eq_one (r : Fin 4 → ℂ) (hr : ∏ i, r i = 1) (θ : Phase) : e4 (torusWeights r θ) = 1 := by
  simpa only [e4, Fin.prod_univ_four] using prod_torusWeights r hr θ

theorem integrable_parts (r : Fin 4 → ℂ) (hreg : IsRegular r) (n : ℕ) (j : Fin 5) :
    Integrable (fun θ : Phase => parts (torusWeights r θ) n j) torusMeasure := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply continuous_iff_continuousAt.mpr
  intro θ
  exact (continuousAt_parts _ (hreg θ) n j).comp (continuous_torusWeights r).continuousAt

/-- The `n`th component for `n ≥ 1`. The value at zero fixes an extension to ℕ.
The orbit index runs through 4, 31, 22, 211, 1111 in that order. -/
noncomputable def component (r : Fin 4 → ℂ) (j : Fin 5) : ℕ → ℂ
  | 0 => 0
  | n+1 => (1/24:ℂ) * ∫ θ : Phase, parts (torusWeights r θ) n j ∂torusMeasure

theorem sum_components (r : Fin 4 → ℂ) (hr : ∏ i, r i=1) (hreg : IsRegular r) (n : ℕ) (hn : 0<n) :
    (a n : ℂ) = ∑ j : Fin 5, component r j n := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1, by omega⟩
  have h := torus_average (k+1) (by omega) r hr
  have hs (θ : Phase) := sum_parts (torusWeights r θ) k (e4_eq_one r hr θ) (hreg θ)
  simp_rw [hs] at h
  rw [integral_finsetSum _ (fun j _ => integrable_parts r hreg k j)] at h
  simp only [component, ← mul_sum]
  linear_combination -h/24

/-- The fifth component across all positive indices is determined by its first value. -/
theorem component_last (r : Fin 4 → ℂ) (hr : ∏ i, r i=1) (hreg : IsRegular r) (n : ℕ) :
    component r 4 (n+1) = component r 4 1 * (-3)^n := by
  change (1/24:ℂ) * (∫ θ : Phase, parts (torusWeights r θ) n 4 ∂torusMeasure) =
    ((1/24:ℂ) * ∫ θ : Phase, parts (torusWeights r θ) 0 4 ∂torusMeasure) * (-3)^n
  have h (θ : Phase) := last_parts (torusWeights r θ) n (e4_eq_one r hr θ) (hreg θ)
  simp_rw [h]
  rw [integral_mul_const]
  ring

theorem last_step (r : Fin 4 → ℂ) (hr : ∏ i, r i=1) (hreg : IsRegular r) (n : ℕ) (hn : 0<n) :
    component r 4 (n+1) = -3 * component r 4 n := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1, by omega⟩
  rw [component_last r hr hreg (k+1), component_last r hr hreg k, pow_succ]
  ring

theorem last_recurrence (r : Fin 4 → ℂ) (hr : ∏ i, r i=1) (hreg : IsRegular r) :
    Actual41.SatisfiesComplex Checks.rec1111 (component r 4) := by
  intro n hn
  simp [Checks.rec1111, Actual41.evalRow, sum_range_succ, last_step r hr hreg n (by omega), Rat.smul_def]

/-- Five well-defined complex periods on the explicit separated-radii torus recover the actual count. -/
theorem base_sum (n : ℕ) (hn : 0<n) : (a n : ℂ) = ∑ j : Fin 5, component baseRadii j n :=
  sum_components baseRadii baseRadii_prod base_regular n hn

theorem base_last_recurrence : Actual41.SatisfiesComplex Checks.rec1111 (component baseRadii 4) :=
  last_recurrence baseRadii baseRadii_prod base_regular

/-- Only four concrete period recurrences are needed for the order-41 count
recurrence. The sum and the geometric component come from the explicit torus. -/
theorem countRecurrence_of_four_periods
    (h4 : Actual41.SatisfiesComplex Checks.rec4 (component baseRadii 0))
    (h31 : Actual41.SatisfiesComplex Actual41.compact31 (component baseRadii 1))
    (h22 : Actual41.SatisfiesComplex Checks.rec22 (component baseRadii 2))
    (h211 : Actual41.SatisfiesComplex Actual41.compact211 (component baseRadii 3)) :
    Actual41.CountRecurrence := by
  apply Actual41.countRecurrence_of_complex_components _ _ _ _ _ ?_ h4 h31 h22 h211 base_last_recurrence
  intro k hk
  simpa only [Fin.sum_univ_five] using base_sum k (by omega)

end P10_A264947.TorusComponents
