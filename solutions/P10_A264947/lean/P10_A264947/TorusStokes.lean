import P10_A264947.TorusAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

namespace P10_A264947
open Finset MeasureTheory

/-- Real parameter for a complete revolution in the i-th circle. -/
noncomputable def angleShift (i : Fin 3) (s : ℝ) : Phase :=
  fun j => if j = i then (s : AddCircle (1:ℝ)) else 0

private theorem continuous_shift (i : Fin 3) : Continuous (angleShift i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simpa [angleShift,h] using (AddCircle.continuous_mk' (1:ℝ))
  · simpa only [angleShift, if_neg h] using (continuous_const : Continuous (fun _ : ℝ => (0 : AddCircle (1:ℝ))))

private theorem angle_end (i : Fin 3) : angleShift i 1 = angleShift i 0 := by
  funext j
  simp [angleShift, AddCircle.coe_period]

/-- The Haar mean of one angular derivative of a globally defined periodic
coefficient is zero. A translation of Haar measure fixes the mean; integration
over one turn then gives the difference of the identical endpoint values. -/
theorem integral_angle_derivative (i : Fin 3) (B D : Phase → ℂ) (hD : Continuous D)
    (hd : ∀ θ s, HasDerivAt (fun u : ℝ => B (angleShift i u + θ))
      (D (angleShift i s + θ)) s) : ∫ θ, D θ ∂torusMeasure = 0 := by
  let F (s : ℝ) (θ : Phase) := D (angleShift i s + θ)
  have hcont : Continuous (Function.uncurry F) :=
    hD.comp (((continuous_shift i).comp continuous_fst).add continuous_snd)
  have hslice (θ : Phase) : (∫ s in (0:ℝ)..1, F s θ) = 0 := by
    have c : Continuous fun s => D (angleShift i s + θ) := hD.comp ((continuous_shift i).add continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd θ s) (c.intervalIntegrable 0 1),
      angle_end, sub_self]
  have hinv : torusMeasure.IsAddLeftInvariant := by unfold torusMeasure; infer_instance
  have htrans (s : ℝ) : (∫ θ, F s θ ∂torusMeasure) = ∫ θ, D θ ∂torusMeasure :=
    integral_add_left_eq_self _ _
  obtain ⟨K,hK⟩ := isCompact_univ.bddAbove_image hD.norm.continuousOn
  have hbound (θ : Phase) : ‖D θ‖ ≤ K := hK (Set.mem_image_of_mem _ (Set.mem_univ θ))
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (0:ℝ) 1)) := by
    rw [Set.uIoc_of_le (by norm_num)]
    exact isFiniteMeasure_restrict.mpr (by simp)
  have hInt : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0:ℝ) 1)).prod torusMeasure) :=
    Integrable.of_bound hcont.aestronglyMeasurable K (Filter.Eventually.of_forall (fun p => hbound _))
  have eq := intervalIntegral_integral_swap hInt
  simp only [htrans, hslice, integral_zero, intervalIntegral.integral_const, sub_zero, one_smul] at eq
  exact eq

/-- Stokes' identity for the pullback of a two-form to the three-torus.
The three coefficients use cyclic orientation in the angular coordinates. -/
theorem integral_exact_three_form (B D : Fin 3 → Phase → ℂ) (hc : ∀ i, Continuous (D i))
    (hd : ∀ i θ s, HasDerivAt (fun u : ℝ => B i (angleShift i u + θ))
      (D i (angleShift i s + θ)) s) : (∫ θ, ∑ i, D i θ ∂torusMeasure) = 0 := by
  rw [integral_finsetSum]
  · exact sum_eq_zero fun i _ => integral_angle_derivative i _ _ (hc i) (hd i)
  · exact fun i _ => (hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end P10_A264947
