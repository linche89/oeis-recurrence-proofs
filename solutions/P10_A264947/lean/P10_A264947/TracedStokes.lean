import P10_A264947.RootTrace
import P10_A264947.TorusComponents
import P10_A264947.TorusDerivatives

namespace P10_A264947
open RowSpectrum RegularSpectrum MeasureTheory

noncomputable def torusCoefficients (r : Fin 4 → ℂ) (θ : Phase) :=
  (e2 (torusWeights r θ), e3 (torusWeights r θ))

theorem continuous_torusCoefficients (r : Fin 4 → ℂ) : Continuous (torusCoefficients r) := by
  have hc (i : Fin 4) : Continuous (fun θ => torusWeights r θ i) :=
    (continuous_apply i).comp (continuous_torusWeights r)
  unfold torusCoefficients e2 e3
  fun_prop (disch := apply hc)

/-- Stokes on the actual spectral torus after summing a primitive over the
four roots. Smoothness and the angular chain rule are used only locally,
so the primitive can have monodromy on the cover. -/
theorem integral_traced_divergence (r : Fin 4 → ℂ) (reg : TorusComponents.IsRegular r)
    (B V : Fin 3 → Phase × ℂ → ℂ)
    (hc : ∀ i θ u, u^4=(torusCoefficients r θ).1*u^2+2*(torusCoefficients r θ).2*u+3 →
      ContinuousAt (V i) (θ,u))
    (hd : ∀ i θ x (z : ℝ → ℂ),
      let η := fun t => angleShift i t + θ
      let w := torusWeights r (η x)
      z x^4=e2 w*z x^2+2*e3 w*z x+3 →
      HasDerivAt z (rootVelocity (e2 w) (e3 w) (e2Velocity i w) (e3Velocity i w) (z x)) x →
      HasDerivAt (fun t => B i (η t,z t)) (V i (η x,z x)) x) :
    (∫ θ : Phase, ∑ i, rootTrace (torusCoefficients r θ) (fun u => V i (θ,u)) ∂torusMeasure) = 0 := by
  apply integral_exact_three_form
    (fun i θ => rootTrace (torusCoefficients r θ) (fun u => B i (θ,u)))
  · intro i
    exact continuous_iff_continuousAt.mpr fun θ => continuousAt_rootTrace _ _
      (continuous_torusCoefficients r).continuousAt (reg θ) (V i) (hc i θ)
  · intro i θ x
    obtain ⟨_,he,hf⟩ := hasDerivAt_elementary_angle r θ i x
    exact hasDerivAt_rootTrace he hf (reg _) (fun t u => B i (angleShift i t+θ,u))
      (fun u => V i (angleShift i x+θ,u)) (hd i θ x)

end P10_A264947
