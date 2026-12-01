import P10_A264947.Type22Pullback
import P10_A264947.Type22LargeRadii

namespace P10_A264947.Type22Chart
open RowSpectrum RegularSpectrum
noncomputable section

/-- The same signed angular density formula on any determinant-normalized
color specialization in the common regular coefficient region. -/
theorem pair_weight_pullback_of_gap (w : Fin 4 → ℂ) (hdisc : disc (e2 w) (e3 w)≠0)
    (hvd : Type4Chart.colorVand w≠0) (hgap : PairGap (e2 w) (e3 w)) {u v : ℂ} (hne : u≠v)
    (hu : u^4=e2 w*u^2+2*e3 w*u+3) (hv : v^4=e2 w*v^2+2*e3 w*v+3) :
    let s := u+v
    let p := u*v
    let x := Xc (e1 w) s
    let y := Yc s p
    let t := Tc p
    amp x y t^2 * turn^3 =
      (1/8:ℂ)*(formNumerator x y t/(Type4Chart.colorVand w/p^3))*angularDensity w s p := by
  obtain ⟨hs,hp,_,h4,_,hH,_,_,_,_⟩ := gap_pair_regular hgap hdisc hne hu hv
  have fn : e3 w≠0 := by
    intro hf
    unfold PairGap at hgap
    rw [hf,norm_zero] at hgap
    linarith [norm_nonneg (e2 w)]
  have hh := (product_resolvent fn hne hu hv).1
  obtain ⟨he,hf⟩ := pair_coordinates hne hu hv
  exact pair_weight_of_jacobian w _ _ hp h4 hH hvd
    (physical_times_sheet_of_coords w _ _ hs hp hh hH he hf)

/-- The three angular gradients of X,y,log t are independent on the common regular torus. -/
theorem angularDensity_ne_of_gap (w : Fin 4 → ℂ) (hdisc : disc (e2 w) (e3 w)≠0)
    (hvd : Type4Chart.colorVand w≠0) (hgap : PairGap (e2 w) (e3 w)) {u v : ℂ} (hne : u≠v)
    (hu : u^4=e2 w*u^2+2*e3 w*u+3) (hv : v^4=e2 w*v^2+2*e3 w*v+3) :
    angularDensity w (u+v) (u*v)≠0 := by
  obtain ⟨hs,hp,_,_,_,hH,_,_,_,_⟩ := gap_pair_regular hgap hdisc hne hu hv
  have fn : e3 w≠0 := by
    intro eq
    unfold PairGap at hgap
    rw [eq,norm_zero] at hgap
    linarith [norm_nonneg (e2 w)]
  have hh := (product_resolvent fn hne hu hv).1
  obtain ⟨he,hf⟩ := pair_coordinates hne hu hv
  have hj := congrArg Matrix.det (physical_times_sheet_of_coords w _ _ hs hp hh hH he hf)
  rw [Matrix.det_mul,colorTangents_det] at hj
  have ht : turn≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hB : (sheetTangents w (u+v) (u*v)).det≠0 := by
    intro hz
    rw [hz,mul_zero] at hj
    exact (mul_ne_zero (pow_ne_zero _ ht) hvd) hj.symm
  rw [angularDensity,Matrix.det_mul,log_jac_det _ _ hp]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hs) (pow_ne_zero _ hp)) hB

end
end P10_A264947.Type22Chart
