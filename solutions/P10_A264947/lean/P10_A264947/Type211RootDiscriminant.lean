import P10_A264947.Type211Chart
import P10_A264947.Type211Hermite
import P10_A264947.RegularCoefficients

/-! The denominator in the archived type-211 spectral weight is the true
quartic root discriminant in the two-marked-root chart. -/
namespace P10_A264947.Type211
open Grid RegularSpectrum
open scoped Hermite

private def rowPoly (l : List Mono) : Expr :=
  l.foldr (fun m p => .add (.mul (.mul (.const m.1) (.pow (.var .y) m.2.1))
    (.pow (.var .t) m.2.2)) p) (.const 0)

private def residual : Expr :=
  let r := Expr.var .t
  let z := Expr.var .y
  rowPoly (coefficientRow 13) -
    (r-1)^2*(3*z-r^2-2*r)^2*(3*z-2*r^3-r^2)^2*(r^3+2*r^2+r+12*z)

private theorem checks : residual.tidy.normZero = true ∧ coefficientRow 14=[(1,0,5)] := by native_decide

variable {A : Type*} [Field A]

private theorem row_value (r z : A) (l : List Mono) :
    (rowPoly l).eval (coords 0 z r) = val r z l := by
  induction l with
  | nil => simp [rowPoly,val,Expr.eval]
  | cons a l ih =>
    change (a.1:A)*z^a.2.1*r^a.2.2+(rowPoly l).eval (coords 0 z r) =
      (a.1:A)*z^a.2.1*r^a.2.2+val r z l
    rw [ih]

theorem spectral_rows (r z : A) : chartAt r z 13 =
    (r-1)^2*(3*z-r^2-2*r)^2*(3*z-2*r^3-r^2)^2*(r^3+2*r^2+r+12*z) ∧ chartAt r z 14=r^5 := by
  obtain ⟨hc,hd⟩ := checks
  have hh := Expr.normZero_sound _ hc (coords (0:A) z r)
  rw [Expr.eval_tidy] at hh
  constructor
  · apply sub_eq_zero.mp
    simpa only [residual,Hermite.eval_sub,Hermite.eval_mul,Hermite.eval_add,Hermite.eval_pow,
      Expr.eval,coords,row_value,chartAt,Int.cast_natCast,Nat.cast_ofNat,Nat.cast_one,Int.cast_ofNat,Int.cast_one] using hh
  · simp [chartAt,hd,val]

/-- Discriminant of x⁴ − e x² − 2 f x − 3 z. -/
private def scaledDisc (e f z : A) : A :=
  -16*(3*e^4*z-e^3*f^2+72*e^2*z^2-108*e*f^2*z+27*f^4+432*z^3)

variable [CharZero A]

private theorem chart_discriminant_value (r z : A) (hr : r ≠ 0) :
    chartAt r z 13 / chartAt r z 14 = scaledDisc (chartE r z) (chartF r z) z := by
  obtain ⟨hN,hd⟩ := spectral_rows r z
  rw [hN,hd,scaledDisc,chartE,chartF]
  field_simp [hr]
  ring

/-- The two distinct roots u,v are measured in units of u. The root
discriminant has weight twelve under that change of scale. -/
theorem spectral_discriminant (E F u v : A) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (h1 : u^4=E*u^2+2*F*u+3) (h2 : v^4=E*v^2+2*F*v+3) :
    chartAt (v/u) (1/u^4) 13 / chartAt (v/u) (1/u^4) 14 = disc E F/u^12 := by
  let r := v/u
  let z := 1/u^4
  let e := E/u^2
  let f := F/u^3
  have hr : r ≠ 0 := div_ne_zero hv hu
  have hneq : r ≠ 1 := by
    intro h
    apply huv
    exact ((div_eq_one_iff_eq hu).mp h).symm
  have hu' : 1=e+2*f+3*z := by
    dsimp [e,f,z]
    field_simp [hu]
    linear_combination h1
  have hv' : r^4=e*r^2+2*f*r+3*z := by
    dsimp [e,f,r,z]
    field_simp [hu]
    linear_combination h2
  obtain ⟨he,hf⟩ := two_roots r z e f hr hneq hu' hv'
  change chartAt r z 13/chartAt r z 14 = _
  rw [chart_discriminant_value r z hr, ← he, ← hf]
  dsimp [scaledDisc,disc,e,f,z]
  field_simp [hu]

theorem spectral_discriminant_ne (E F u v : A) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (h1 : u^4=E*u^2+2*F*u+3) (h2 : v^4=E*v^2+2*F*v+3) (hd : disc E F ≠ 0) :
    chartAt (v/u) (1/u^4) 13 ≠ 0 ∧ chartAt (v/u) (1/u^4) 14 ≠ 0 := by
  have he := spectral_discriminant E F u v hu hv huv h1 h2
  have hn : disc E F/u^12 ≠ 0 := div_ne_zero hd (pow_ne_zero _ hu)
  rw [← he] at hn
  exact ⟨fun hz => hn (by rw [hz,zero_div]), fun hz => hn (by rw [hz,div_zero])⟩

private def weightRowIndex : Fin 4 → ℕ := ![10,12,17,20]

private def weightFactor (r z : Expr) : Fin 4 → Expr :=
  ![8*z*(r-1)*(3*z-r^2-2*r)^2*(r^3+2*r^2+r+12*z),2*r^3,
    2*(r-1)*(3*z-r^2-2*r),2*(r-1)*(3*z-2*r^3-r^2)]

private def weightResidual (i : Fin 4) : Expr :=
  rowPoly (coefficientRow (weightRowIndex i)) - weightFactor (.var .t) (.var .y) i

private theorem weight_checks : ∀ i, (weightResidual i).tidy.normZero = true := by native_decide

/-- All four additional denominators of the normalized spectral amplitude
are factors of the archived discriminant or powers of nonzero parameters. -/
theorem spectral_weight_poles (r z : A) (hr : r ≠ 0) (hz : z ≠ 0) (hd : chartAt r z 13 ≠ 0) :
    amplitudeDen r z ≠ 0 ∧ chartAt r z 12 ≠ 0 ∧ chartAt r z 17 ≠ 0 ∧ chartAt r z 20 ≠ 0 := by
  have hn := (spectral_rows r z).1
  have h1 : r-1 ≠ 0 := by intro h; apply hd; rw [hn,h]; ring
  have h2 : 3*z-r^2-2*r ≠ 0 := by intro h; apply hd; rw [hn,h]; ring
  have h3 : 3*z-2*r^3-r^2 ≠ 0 := by intro h; apply hd; rw [hn,h]; ring
  have h4 : r^3+2*r^2+r+12*z ≠ 0 := by intro h; apply hd; rw [hn,h]; ring
  have hv (i : Fin 4) : chartAt r z (weightRowIndex i) =
      (weightFactor (.var .t) (.var .y) i).eval (coords (0:A) z r) := by
    have he := Expr.normZero_sound _ (weight_checks i) (coords (0:A) z r)
    apply sub_eq_zero.mp
    simpa only [Expr.eval_tidy,weightResidual,Hermite.eval_sub,row_value,chartAt] using he
  have e0 := hv 0
  have e1 := hv 1
  have e2 := hv 2
  have e3 := hv 3
  simp [weightRowIndex,weightFactor,Expr.eval,coords] at e0 e1 e2 e3
  rw [amplitudeDen,e0,e1,e2,e3]
  simp [h1,h2,h3,h4,hr,hz]

end P10_A264947.Type211
