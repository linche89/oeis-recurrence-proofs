import P10_A264947.Type211AngularCoordinates
import P10_A264947.Type211TorusWeight

namespace P10_A264947.Type211
open RowSpectrum RegularSpectrum
noncomputable section

private theorem scaled_raw (w : Fin 4 → ℂ) (u c e f : ℂ) (hw : e4 w=1)
    (hu : u≠0) (hc : c≠0) (he : e2 w=u^2*e) (hf : e3 w=u^3*f)
    (hd : 4*c^3-2*e*c-2*f≠0) :
    rawMode w (c*u) = ((e1 w/u)*c^2+2*e*c+3*f+4*(1/u^4)/c)/(4*c^3-2*e*c-2*f) := by
  unfold rawMode
  rw [hw,he,hf]
  have den : 4*(c*u)^3-2*(u^2*e)*(c*u)-2*(u^3*f) = u^3*(4*c^3-2*e*c-2*f) := by ring
  rw [den]
  field_simp [hu,hc,hd] <;> ring

/-- Both archived linear-in-X amplitudes agree with the actual doubled and
omitted modes on the normalized simple-root locus. -/
theorem markedModes (w : Fin 4 → ℂ) (u v : ℂ) (hw : e4 w=1)
    (hu : u≠0) (hv : v≠0) (huv : u≠v) (hd : disc (e2 w) (e3 w)≠0)
    (uRoot : u^4=e2 w*u^2+2*e3 w*u+3) (vRoot : v^4=e2 w*v^2+2*e3 w*v+3)
    (h17 : chartAt (v/u) (1/u^4) 17≠0) (h20 : chartAt (v/u) (1/u^4) 20≠0) :
    let x := e1 w/u
    let r := v/u
    let z := 1/u^4
    rawMode w u = modeNumerator 15 x r z/chartAt r z 17 ∧
      rawMode w v = modeNumerator 18 x r z/chartAt r z 20 := by
  let x := e1 w/u
  let r := v/u
  let z := 1/u^4
  let e := chartE r z
  let f := chartF r z
  have hr : r≠0 := div_ne_zero hv hu
  have rv : r*u=v := div_mul_cancel₀ _ hu
  obtain ⟨he,hf⟩ := two_root_coordinates hu hv huv uRoot vRoot
  have den (a c : ℂ) (ac : c*u=a) (ha : a^4=e2 w*a^2+2*e3 w*a+3) :
      4*c^3-2*e*c-2*f ≠ 0 := by
    intro heq
    have hden : 4*a^3-2*e2 w*a-2*e3 w=0 := by
      rw [← ac,he,hf]
      change 4*(c*u)^3-2*(u^2*e)*(c*u)-2*(u^3*f)=0
      linear_combination u^3*heq
    exact hd ((bezout_root _ _ _ ha).symm.trans (by rw [hden,mul_zero]))
  have h1 : 4-2*e-2*f≠0 := by simpa only [one_pow,mul_one] using den u 1 (one_mul u) uRoot
  have h2 := den v r rv vRoot
  obtain ⟨b1,br⟩ := mode_weights x r z hr
  change rawMode w u = _ ∧ rawMode w v = _
  constructor
  · have eq := scaled_raw w u 1 e f hw hu one_ne_zero he hf (den u 1 (one_mul u) uRoot)
    simp only [one_mul,mul_one,one_pow,div_one] at eq
    rw [eq]
    apply (div_eq_div_iff h1 h17).mpr
    exact b1.symm
  · have eq := scaled_raw w u r e f hw hu hr he hf h2
    rw [rv] at eq
    rw [eq]
    apply (div_eq_div_iff h2 h20).mpr
    exact br.symm

end
end P10_A264947.Type211
