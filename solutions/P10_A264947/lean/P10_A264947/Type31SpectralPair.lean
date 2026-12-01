import P10_A264947.Type31Weights
import P10_A264947.Type22Chart

/-! Identify the two amplitudes in the type-31 chart with the actual
partial fractions of the counting sequence at an ordered pair of distinct roots. -/
namespace P10_A264947.Type31
open Grid RowSpectrum RegularSpectrum
noncomputable section

def coordinates (a u v : ℂ) := coords (a/u) (v/u) (1/(u^3*v))

private theorem root_ne {e f u : ℂ} (h : u^4=e*u^2+2*f*u+3) : u≠0 := by
  rintro rfl
  norm_num at h

theorem normalized_coordinates {E F u v : ℂ} (hne : u≠v)
    (hu : u^4=E*u^2+2*F*u+3) (hv : v^4=E*v^2+2*F*v+3) :
    E/u^2=chartE (v/u) (1/(u^3*v)) ∧ F/u^3=chartF (v/u) (1/(u^3*v)) := by
  obtain ⟨he,hf⟩ := Type22Chart.pair_coordinates hne hu hv
  constructor
  · rw [he]
    unfold chartE Type22Chart.chartE
    field_simp [root_ne hu,root_ne hv]
    ring
  · rw [hf]
    unfold chartF Type22Chart.chartF
    field_simp [root_ne hu,root_ne hv]

private theorem amplitude_raw (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w) (hn : e4 w=1) (i : Fin 4) :
    amplitude w l i = (e1 w*l i^2+2*e2 w*l i+3*e3 w+4/l i) /
      (4*(l i)^3-2*e2 w*l i-2*e3 w) := by
  have hu := root_ne (by simpa only [hn,mul_one] using hr i)
  rw [amplitude,modes,rootDen_derivative w l hl hr,div_right_comm]
  change (e1 w*l i^3+2*e2 w*l i^2+3*e3 w*l i+4*e4 w)/l i/_ = _
  rw [hn]
  congr 1
  field_simp [hu]

theorem spectral_modes (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w) (hn : e4 w=1)
    {i j : Fin 4} (hij : i≠j) :
    let q := coordinates (e1 w) (l i) (l j)
    amplitude w l i=b1 (q .X) (q .y) (q .t) ∧ amplitude w l j=br (q .X) (q .y) (q .t) := by
  let u := l i
  let v := l j
  have ru : u^4=e2 w*u^2+2*e3 w*u+3 := by simpa only [u,hn,mul_one] using hr i
  have rv : v^4=e2 w*v^2+2*e3 w*v+3 := by simpa only [v,hn,mul_one] using hr j
  have hu := root_ne ru
  have hv := root_ne rv
  obtain ⟨he,hf⟩ := normalized_coordinates (hl.ne hij) ru rv
  dsimp only [coordinates,coords,b1,br]
  rw [amplitude_raw w l hl hr hn i,amplitude_raw w l hl hr hn j]
  change ((e1 w*u^2+2*e2 w*u+3*e3 w+4/u)/_ = _ ∧ (e1 w*v^2+2*e2 w*v+3*e3 w+4/v)/_ = _)
  rw [← he,← hf]
  dsimp only [u,v] at hu hv ⊢
  constructor
  · conv_rhs => rw [← mul_div_mul_left _ _ (pow_ne_zero 3 hu)]
    congr 1 <;> field_simp [hu,hv]
  · conv_rhs => rw [← mul_div_mul_left _ _ (pow_ne_zero 3 hu)]
    congr 1 <;> field_simp [hu,hv]

/-- The four normalized colors give the physical square root used on the
ordered-pair chart. -/
theorem signed_discriminant (w : Fin 4 → ℂ) {u v : ℂ} (hd : u≠v)
    (ru : u^4=e2 w*u^2+2*e3 w*u+3) (rv : v^4=e2 w*v^2+2*e3 w*v+3)
    (hn : e4 w=1) :
    (Type4Chart.colorVand (fun i => w i/u))^2 = discriminant (coordinates (e1 w) u v) := by
  obtain ⟨he,hf⟩ := normalized_coordinates hd ru rv
  let z (i : Fin 4) := w i/u
  let q := coordinates (e1 w) u v
  have a : q .X = z 0+z 1+z 2+z 3 := by
    change (w 0+w 1+w 2+w 3)/u=_
    dsimp only [z]; ring
  have b : e.eval q = z 0*z 1+z 0*z 2+z 0*z 3+z 1*z 2+z 1*z 3+z 2*z 3 := by
    have ev : e.eval q = chartE (v/u) (1/(u^3*v)) := by
      simp [e,q,coordinates,coords,chartE,r,t,Expr.eval]
    rw [ev,← he]
    dsimp only [e2,z]; ring
  have c : doubleF.eval q/2 = z 0*z 1*z 2+z 0*z 1*z 3+z 0*z 2*z 3+z 1*z 2*z 3 := by
    have ev : doubleF.eval q/2 = chartF (v/u) (1/(u^3*v)) := by
      simp [doubleF,q,coordinates,coords,chartF,r,t,Expr.eval]
    rw [ev,← hf]
    dsimp only [e3,z]; ring
  have m : q .y * q .t = z 0*z 1*z 2*z 3 := by
    change (v/u)*(1/(u^3*v)) = _
    have prod : w 0*w 1*w 2*w 3=1 := hn
    dsimp only [z]
    field_simp [root_ne ru,root_ne rv]
    linear_combination -prod
  change ((z 0-z 1)*(z 0-z 2)*(z 0-z 3)*(z 1-z 2)*(z 1-z 3)*(z 2-z 3))^2 =
    colorDisc (q .X) (e.eval q) (doubleF.eval q/2) (q .y*q .t)
  rw [a,b,c,m]
  exact (color_roots _ _ _ _).symm

theorem torus_pair_weight (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w) (hn : e4 w=1)
    {i j : Fin 4} (hij : i≠j) :
    let q := coordinates (e1 w) (l i) (l j)
    spectralWeight q = ((q .y-1)*(q .y-3*q .t+2)*(2*(q .y)^2+q .y-3*q .t)/(2*q .y)) *
      amplitude w l i^3*amplitude w l j := by
  obtain ⟨hu,hv⟩ := spectral_modes w l hl hr hn hij
  dsimp only
  rw [spectral_weight,← hu,← hv]

end
end P10_A264947.Type31
