import P10_A264947.TorusAverage
import Mathlib.Tactic

namespace P10_A264947
open Finset RowSpectrum

/-- Separated positive radii with product one. -/
noncomputable def baseRadii : Fin 4 → ℂ := ![10^6,10^3,10,(10^10 : ℂ)⁻¹]

theorem baseRadii_prod : ∏ i, baseRadii i = 1 := by
  norm_num [Fin.prod_univ_succ,baseRadii]

private lemma norm_fourier (k : ℤ) (t : AddCircle (1:ℝ)) : ‖fourier k t‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private theorem char_norm (r : Fin 4 → ℂ) (θ : Phase) (i : Fin 4) : ‖torusWeights r θ i‖ = ‖r i‖ := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [torusWeights, Fin.snoc_last, norm_mul, norm_prod, norm_fourier, prod_const_one, mul_one]
  · simp only [torusWeights, Fin.snoc_castSucc, norm_mul, norm_fourier, mul_one]

private theorem norm_sum5 (a b c d e : ℂ) :
    ‖a+b+c+d+e‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖+‖e‖ := by
  linarith [norm_add_le a b, norm_add_le (a+b) c, norm_add_le (a+b+c) d,
    norm_add_le (a+b+c+d) e]

/-- At every point of the chosen torus the quartic discriminant is nonzero.
The term E³F² dominates the other five terms throughout this torus. -/
theorem baseRadii_discriminant (θ : Phase) :
    let w := torusWeights baseRadii θ
    let E := e2 w
    let F := e3 w;
    -16*(3*E^4-E^3*F^2+72*E^2-108*E*F^2+27*F^4+432) ≠ 0 := by
  let w := torusWeights baseRadii θ
  let E := e2 w
  let F := e3 w
  change -16*(3*E^4-E^3*F^2+72*E^2-108*E*F^2+27*F^4+432) ≠ 0
  have h0 : ‖w 0‖=(10:ℝ)^6 := by rw [char_norm]; norm_num [baseRadii]
  have h1 : ‖w 1‖=(10:ℝ)^3 := by rw [char_norm]; norm_num [baseRadii]
  have h2 : ‖w 2‖=(10:ℝ) := by rw [char_norm]; change ‖(10:ℂ)‖ = _; norm_num
  have h3 : ‖w 3‖=(10^10:ℝ)⁻¹ := by rw [char_norm]; change ‖(10^10:ℂ)⁻¹‖ = _; norm_num
  have er : ‖E-w 0*w 1‖ ≤ 2*10^7 := by
    rw [show E-w 0*w 1 = w 0*w 2+w 0*w 3+w 1*w 2+w 1*w 3+w 2*w 3 by
      dsimp [E,e2]; ring]
    calc
      _ ≤ _ := norm_sum5 _ _ _ _ _
      _ ≤ _ := by norm_num [norm_mul,h0,h1,h2,h3]
  have fr : ‖F-w 0*w 1*w 2‖ ≤ 1 := by
    rw [show F-w 0*w 1*w 2 = w 0*w 1*w 3+w 0*w 2*w 3+w 1*w 2*w 3 by dsimp [F,e3];ring]
    calc
      _ ≤ ‖w 0*w 1*w 3‖+‖w 0*w 2*w 3‖+‖w 1*w 2*w 3‖ := by
        linarith [norm_add_le (w 0*w 1*w 3 + w 0*w 2*w 3) (w 1*w 2*w 3),
          norm_add_le (w 0*w 1*w 3) (w 0*w 2*w 3)]
      _ ≤ _ := by norm_num [norm_mul,h0,h1,h2,h3]
  have boundE := abs_norm_sub_norm_le E (w 0*w 1)
  have boundF := abs_norm_sub_norm_le F (w 0*w 1*w 2)
  have e := (abs_le.mp (boundE.trans er))
  have f := (abs_le.mp (boundF.trans fr))
  simp only [norm_mul,h0,h1,h2] at e f
  have eLo : 5*10^8 ≤ ‖E‖ := by norm_num at e ⊢;linarith
  have eHi : ‖E‖ ≤ 2*10^9 := by norm_num at e ⊢;linarith
  have fLo : 5*10^9 ≤ ‖F‖ := by norm_num at f ⊢;linarith
  have fHi : ‖F‖ ≤ 2*10^10 := by norm_num at f ⊢;linarith
  intro h
  have heq : E^3*F^2 = 3*E^4+72*E^2+(-108)*E*F^2+27*F^4+432 := by
    linear_combination h / 16
  have ha := norm_sum5 (3*E^4) (72*E^2) ((-108)*E*F^2) (27*F^4) 432
  rw [← heq] at ha
  norm_num only [norm_mul, norm_pow, norm_neg, Complex.norm_natCast, Nat.cast_ofNat,
    Complex.norm_ofNat] at ha
  have larger : ((5*10^8:ℝ)^3 * (5*10^9)^2) ≤ ‖E‖^3 * ‖F‖^2 := by gcongr
  have smaller : 3*‖E‖^4+72*‖E‖^2+108*‖E‖*‖F‖^2+27*‖F‖^4+432 ≤
    3*(2*10^9:ℝ)^4+72*(2*10^9)^2+108*(2*10^9)*(2*10^10)^2+27*(2*10^10)^4+432 := by gcongr
  linarith

end P10_A264947
