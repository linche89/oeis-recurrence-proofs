import P10_A264947.Type4SheetEvaluation
import P10_A264947.Type4SheetSpeeds
import P10_A264947.MellinPositive

namespace P10_A264947.Type4.RationalChart
open Grid RowSpectrum RegularSpectrum Mellin TorusComponents TracePullback
noncomputable section

def sheetModel (r : Fin 4 → ℂ) (hr : ∏ i,r i=1) (reg : TorusComponents.IsRegular r) (sheets : Sheets r)
    (C : Chart r) (hJ : ∀ p, OnRoot r p → C.J p = angleMatrix (torusWeights r p.1) p.2) :
    Evaluation C periodDerivs where
  val := onSheet r
  atRoot := sheet_evaluation r hr sheets
  regular := sheet_continuous r hr sheets
  gradient := by
    intro f k θ x z
    dsimp only
    intro hzroot hz
    have h := sheet_function_derivative r hr reg sheets θ k x z hzroot hz f.val f.property
    let p : Point := (angleShift k x+θ,z x)
    change HasDerivAt _ (∑ j, onSheet r (periodDerivs j f) p * C.J p j k) x
    rw [hJ p hzroot]
    apply h.congr_deriv
    apply Finset.sum_congr rfl
    intro j _
    rw [onSheet,periodDerivs_apply]
    rfl

private def scalePeriod (c : ℂ) (P : ClosedPeriod ℂ Carrier) : ClosedPeriod ℂ Carrier :=
  { P with integrate := c • P.integrate
           stokes_x := fun f => by simp [P.stokes_x]
           stokes_y := fun f => by simp [P.stokes_y]
           stokes_theta := fun f => by simp [P.stokes_theta] }

/-- On a regular sheet contour, the actual type-4 component supplies the
moments of the finite algebra on which the compressed Ore certificate holds. -/
theorem model_on_chart (check : Checks.ore4_check=true) (r : Fin 4 → ℂ)
    (hr : ∏ i,r i=1) (reg : TorusComponents.IsRegular r) (sheets : Sheets r)
    (C : Chart r) (hJ : ∀ p, OnRoot r p → C.J p = angleMatrix (torusWeights r p.1) p.2) :
    Nonempty (Type4Model (component r 0)) := by
  let E := sheetModel r hr reg sheets C hJ
  obtain ⟨hx,hy,ht⟩ := periodDerivs_t
  let P := closedPeriod reg C periodDerivs E parameterUnit hx hy ht
  let c := (1/24:ℂ)/(4*angularFactor^3)
  have hv (θ : Phase) : Type4Chart.colorVand (torusWeights r θ) ≠ 0 := by
    obtain ⟨l,_,hs⟩ := exists_simple_roots _ _ (reg θ)
    exact (sheets θ (l 0) (hs 0)).distinct_colors
  obtain ⟨l,_,hs⟩ := exists_simple_roots _ _ (reg 0)
  obtain ⟨hreg,hpole⟩ := ambient_regular _ _ (weights_prod_one r hr 0) (hs 0) (sheets 0 _ (hs 0))
  refine ⟨⟨Carrier, scalePeriod c P, amplitudeElement, ?_, ?_⟩⟩
  · intro n hn
    obtain ⟨m,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    exact component_moment hr reg hv C periodDerivs E parameterUnit hx hy ht amplitudeElement hJ
      (sheet_unit r hr sheets) (sheet_amplitude r hr sheets) m
  · exact carrier_certificate check hreg hpole (scalePeriod c P) rfl rfl rfl rfl

end
end P10_A264947.Type4.RationalChart
