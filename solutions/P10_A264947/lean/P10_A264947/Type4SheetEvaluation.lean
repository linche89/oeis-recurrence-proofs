import P10_A264947.Type4Specialization
import P10_A264947.Type4RegularModel
import P10_A264947.TracePullback

namespace P10_A264947.Type4.RationalChart
open Type4Chart RowSpectrum Grid Hermite TracePullback
noncomputable section

abbrev Sheets (r : Fin 4 → ℂ) :=
  ∀ (θ : Phase) (u : ℂ), let w := torusWeights r θ
    u^4=e2 w*u^2+2*e3 w*u+3 → RegularSheet w u

def onSheet (r : Fin 4 → ℂ) (f : Carrier) (p : Point) :=
  valueAt (sheetPoint (torusWeights r p.1) p.2) f.val

theorem weights_prod_one (r : Fin 4 → ℂ) (hr : ∏ i,r i=1) (θ : Phase) : e4 (torusWeights r θ)=1 := by
  simpa only [e4,Fin.prod_univ_four] using prod_torusWeights r hr θ

theorem sheet_evaluation (r : Fin 4 → ℂ) (hr : ∏ i,r i=1) (sheets : Sheets r)
    (p : Point) (hu : OnRoot r p) :
    ∃ ev : Carrier →ₐ[ℂ] ℂ, ∀ f, onSheet r f p=ev f := by
  let q := sheetPoint (torusWeights r p.1) p.2
  have inc : carrierAlgebra ≤ regularAt q := chart_regular_at _ _ (weights_prod_one r hr p.1) hu (sheets _ _ hu)
  exact ⟨(evaluation q).comp (Subalgebra.inclusion inc), fun _ => rfl⟩

theorem sheet_continuous (r : Fin 4 → ℂ) (hr : ∏ i,r i=1) (sheets : Sheets r) (f : Carrier) :
    RegularAtRoots r (onSheet r f) := by
  intro p hp
  let w := torusWeights r p.1
  let u := p.2
  have hs := sheets p.1 u hp
  have hw : e4 w=1 := weights_prod_one r hr p.1
  have nz (i : Fin 4) : w i ≠ 0 := by
    intro hz
    have v := Finset.prod_eq_zero (Finset.mem_univ i) hz
    exact one_ne_zero (hw.symm.trans (by simpa [e4,Fin.prod_univ_four] using v))
  have equation : u^4 = e2 w*u^2+2*e3 w*u+3 := hp
  have hd := root_add_color_ne w u nz hs.distinct_colors
    (show u^4=e2 w*u^2+2*e3 w*u+3*e4 w from by rw [hw,mul_one]; exact equation)
  have pts : ContinuousAt (fun t : Point => sheetPoint (torusWeights r t.1) t.2) p := by
    apply continuousAt_pi.mpr
    intro i
    let W := fun t : Point => torusWeights r t.1 i.castSucc
    have hW : ContinuousAt W p := ((continuous_apply i.castSucc).comp
      ((continuous_torusWeights r).comp continuous_fst)).continuousAt
    exact hW.div (continuousAt_snd.add hW) (hd _)
  exact ContinuousAt.comp (f := fun t : Point => sheetPoint (torusWeights r t.1) t.2) (x := p)
    (continuousAt_valueAt (chart_regular_at w u hw hp hs f.property)) pts

theorem sheet_unit (r : Fin 4 → ℂ) (hr : ∏ i,r i=1) (sheets : Sheets r)
    (p : Point) (hu : OnRoot r p) : onSheet r (parameterUnit : Carrier) p=chartT p.2 :=
  ((chart_values _ _ (weights_prod_one r hr _) hu (sheets _ _ hu)).1 .t).value_eq

theorem sheet_amplitude (r : Fin 4 → ℂ) (hr : ∏ i,r i=1) (sheets : Sheets r)
    (p : Point) (hu : OnRoot r p) : onSheet r amplitudeElement p =
      ellipticWeight (torusWeights r p.1) 0 p.2 := by
  let w := torusWeights r p.1
  let q := sheetPoint w p.2
  let v := spectralCoords w p.2
  have hs := sheets p.1 p.2 hu
  obtain ⟨coord,sq⟩ := chart_values w p.2 (weights_prod_one r hr p.1) hu hs
  have one : HasValue q 1 1 := by simpa using HasValue.const q 1
  have two : HasValue q 2 2 := by simpa only [one_add_one_eq_two] using one.add one
  have N := ((((coord .X).add two).sub (coord .y)).sub (two.mul (coord .t))).pow 4
  have H : HasValue q (amplitudeDenominator (genericCoords .y) (genericCoords .t))
      (amplitudeDenominator (v .y) (v .t)) := by
    simpa only [amplitude_pole_value] using expr_value q genericCoords v coord (poleExpr .amplitude)
  have a := (N.div (H.pow 3) (pow_ne_zero 3 hs.chartH)).div sq hs.square_root_ne_zero
  have he : onSheet r amplitudeElement p =
      chartAmplitude v (spectralSquareRoot w p.2) := a.value_eq
  simpa only [ellipticWeight,pow_zero,div_one,chartAmplitude,v,w,amplitudeDenominator,
    spectralCoords,coords,spectralSquareRoot] using he

end
end P10_A264947.Type4.RationalChart
