import P10_A264947.Type4Angular
import P10_A264947.Type4RootParameters

namespace P10_A264947.Type4
open Type4Chart RegularSpectrum RowSpectrum
noncomputable section

def parameterSpeed (w : Fin 4 → ℂ) (u : ℂ) (k j : Fin 3) : ℂ :=
  (angleVelocity k w j.castSucc*u-w j.castSucc*rootSpeed w u k)/(u+w j.castSucc)^2

theorem marked_along (r : Fin 4 → ℂ) (θ : Phase) (k j : Fin 3) (x : ℝ) (z : ℝ → ℂ)
    (hz : HasDerivAt z (rootSpeed (torusWeights r (angleShift k x+θ)) (z x) k) x)
    (hn : z x+(torusWeights r (angleShift k x+θ)) j.castSucc ≠ 0) :
    HasDerivAt (fun t => markedParameters (torusWeights r (angleShift k t+θ)) (z t) j.castSucc)
      (parameterSpeed (torusWeights r (angleShift k x+θ)) (z x) k j) x := by
  have h := hasDerivAt_weight_angle r θ k j.castSucc x
  apply (h.div (hz.add h) hn).congr_deriv
  unfold parameterSpeed
  simp only [Pi.add_apply]
  field_simp [hn]
  ring

/-- Along an actual angular path, `angleMatrix` records the derivatives of X,
y and t divided by t in its final row. -/
theorem chart_along (r : Fin 4 → ℂ) (θ : Phase) (k : Fin 3) (x : ℝ) (z : ℝ → ℂ)
    (hz : HasDerivAt z (rootSpeed (torusWeights r (angleShift k x+θ)) (z x) k) x)
    (hn : z x ≠ 0) :
    let w := fun t => torusWeights r (angleShift k t+θ)
    let J := angleMatrix (w x) (z x)
    HasDerivAt (fun t => chartX (w t) (z t)) (J 0 k) x ∧
      HasDerivAt (fun t => chartY (w t) (z t)) (J 1 k) x ∧
      HasDerivAt (fun t => chartT (z t)) (chartT (z x)*J 2 k) x := by
  let w := fun t => torusWeights r (angleShift k t+θ)
  obtain ⟨ha,_,hf⟩ := hasDerivAt_elementary_angle r θ k x
  refine ⟨ha.div hz hn,?_,?_⟩
  · apply (hf.div (hz.fun_pow 3) (pow_ne_zero _ hn)).congr_deriv
    change _ = (e3Velocity k (w x)*z x-3*e3 (w x)*rootSpeed (w x) (z x) k)/(z x)^4
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    field_simp [hn]
    ring
  · apply ((hasDerivAt_const x (1:ℂ)).div (hz.fun_pow 4) (pow_ne_zero _ hn)).congr_deriv
    change _ = (1/(z x)^4)*(-4*rootSpeed (w x) (z x) k/z x)
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    field_simp [hn]
    ring

end
end P10_A264947.Type4
