import P10_A264947.Type22PoleBounds
import P10_A264947.Type22ParameterData

/-! Regularity of all 311 literal rational-function denominators in the
type-22 coefficient table and its terminal operator relation. -/
namespace P10_A264947.Type22Poles
open Type22Chart RowSpectrum TorusComponents
noncomputable section

def AllParameterPolesAvoided (t : ℂ) : Prop :=
  (∀ name row, row ∈ formDenominators name → ∀ d ∈ row, horner d.coefficients t ≠ 0) ∧
  (∀ d ∈ relationDenominators, horner d.coefficients t ≠ 0)

/-- The open coefficient region is sufficient for every parameter denominator,
including those in the terminal relation. -/
theorem parameters_regular (e f p : ℂ) (hp : p ≠ 0) (hs : pairPolynomial e f p=0)
    (hg : PairGap e f) : AllParameterPolesAvoided (Tc p) := by
  have ht : Tc p ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero _ hp)
  have gap := mellin_parameter_gap e f p hp hs hg
  have ok (d : ParameterDenominator) := nonzero d.coefficients (Tc p) ht gap d.checked
  exact ⟨fun _ _ _ d _ => ok d, fun d _ => ok d⟩

/-- All the frozen parameter fractions can be evaluated on every pair of
distinct spectral roots over the chosen integration torus. -/
theorem base_parameters_regular (θ : Phase) {u v : ℂ} (hne : u≠v)
    (hu : u^4=e2 (torusWeights baseRadii θ)*u^2+2*e3 (torusWeights baseRadii θ)*u+3)
    (hv : v^4=e2 (torusWeights baseRadii θ)*v^2+2*e3 (torusWeights baseRadii θ)*v+3) :
    AllParameterPolesAvoided (Tc (u*v)) := by
  have hz {e f x : ℂ} (h : x^4=e*x^2+2*f*x+3) : x≠0 := by
    rintro rfl
    norm_num at h
  exact parameters_regular _ _ _ (mul_ne_zero (hz hu) (hz hv))
    (product_resolvent (base_third_ne θ) hne hu hv).2.2 (base_pairGap θ)

end
end P10_A264947.Type22Poles
