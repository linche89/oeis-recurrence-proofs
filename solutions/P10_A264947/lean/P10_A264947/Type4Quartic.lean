import P10_A264947.Type4Connection
import P10_A264947.Type4Chart

/-! Identify the archived type-4 discriminant with the squared
Vandermonde of the four normalized colors. -/
namespace P10_A264947.Type4
open Grid

private structure DTerm where
  c : ℤ
  b : ℕ
  e₂ : ℕ
  d : ℕ
  e₄ : ℕ

private def terms : List DTerm :=
  [⟨256,0,0,0,3⟩, ⟨-192,1,0,1,2⟩, ⟨-128,0,2,0,2⟩, ⟨144,0,1,2,1⟩, ⟨-27,0,0,4,0⟩,
   ⟨144,2,1,0,2⟩, ⟨-6,2,0,2,1⟩, ⟨-80,1,2,1,1⟩, ⟨18,1,1,3,0⟩, ⟨16,0,4,0,1⟩,
   ⟨-4,0,3,2,0⟩, ⟨-27,4,0,0,2⟩, ⟨18,3,1,1,1⟩, ⟨-4,3,0,3,0⟩, ⟨-4,2,3,0,1⟩,
   ⟨1,2,2,2,0⟩]

private def termValue {R : Type*} [CommRing R] (b c d e : R) (m : DTerm) : R :=
  (m.c : R)*b^m.b*c^m.e₂*d^m.d*e^m.e₄

private def quarticValue {R : Type*} [CommRing R] (b c d e : R) :=
  (terms.map (termValue b c d e)).sum

private def form (b c d e : Expr) : List DTerm → Expr
  | [] => .const 0
  | m :: ms => .add (.mul (.mul (.mul (.mul (.const m.c) (.pow b m.b))
      (.pow c m.e₂)) (.pow d m.d)) (.pow e m.e₄)) (form b c d e ms)

private theorem form_eval {R : Type*} [CommRing R] (v : Axis → R) (b c d e : Expr)
    (l : List DTerm) : (form b c d e l).eval v =
      (l.map (termValue (b.eval v) (c.eval v) (d.eval v) (e.eval v))).sum := by
  induction l with
  | nil => simp [form, Expr.eval]
  | cons m ms ih => simp [form, Expr.eval, termValue, ih]

private def chartQuartic : Expr :=
  form (.neg (.var .X)) (.add (.add (.const 1) (.neg (.mul (.const 2) (.var .y))))
    (.neg (.mul (.const 3) (.var .t)))) (.neg (.var .y)) (.var .t) terms

private theorem discriminant_grid : GridZero ((delta.add (.neg chartQuartic)).tidy) := by
  native_decide

theorem normalized_quartic_discriminant {R : Type*} [Field R] [CharZero R]
    (x y t u v w z : R) (h1 : u+v+w+z=x)
    (h2 : u*v+u*w+u*z+v*w+v*z+w*z=1-2*y-3*t)
    (h3 : u*v*w+u*v*z+u*w*z+v*w*z=y) (h4 : u*v*w*z=t) :
    delta.eval (coords x y t) = ((u-v)*(u-w)*(u-z)*(v-w)*(v-z)*(w-z))^2 := by
  have h := eval_zero _ discriminant_grid (coords x y t)
  have hc : delta.eval (coords x y t) = quarticValue (-x) (1-2*y-3*t) (-y) t := by
    apply sub_eq_zero.mp
    simpa [Expr.eval_tidy, chartQuartic, Expr.eval, form_eval, coords,
      quarticValue, sub_eq_add_neg] using h
  rw [hc, ← h1, ← h2, ← h3, ← h4]
  simp only [quarticValue, terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termValue]
  ring

/-- Use the actual spectral chart of the counting problem. Its signed
square root of Δ is the Vandermonde of the normalized colors wᵢ/u. -/
theorem chart_square_root (w : Fin 4 → ℂ) (u : ℂ) (hu : u ≠ 0)
    (hr : u^4 = RowSpectrum.e2 w*u^2 + 2*RowSpectrum.e3 w*u + 3)
    (hprod : RowSpectrum.e4 w = 1) :
    (Type4Chart.colorVand (fun i => w i / u))^2 =
      delta.eval (coords (Type4Chart.chartX w u) (Type4Chart.chartY w u) (Type4Chart.chartT u)) := by
  apply Eq.symm
  change delta.eval _ = (((w 0/u-w 1/u)*(w 0/u-w 2/u)*(w 0/u-w 3/u)*
    (w 1/u-w 2/u)*(w 1/u-w 3/u)*(w 2/u-w 3/u))^2)
  apply normalized_quartic_discriminant
  · change w 0/u + w 1/u + w 2/u + w 3/u = (w 0+w 1+w 2+w 3)/u
    ring
  · have he := Type4Chart.e2_chart (RowSpectrum.e2 w) (RowSpectrum.e3 w) u hu hr
    calc
      _ = RowSpectrum.e2 w / u^2 := by unfold RowSpectrum.e2; field_simp [hu] <;> ring
      _ = _ := by rw [he]; unfold Type4Chart.chartY Type4Chart.chartT; field_simp [hu] <;> ring
  · unfold Type4Chart.chartY RowSpectrum.e3
    field_simp [hu] <;> ring
  · unfold Type4Chart.chartT
    change w 0*w 1*w 2*w 3 = 1 at hprod
    calc
      _ = (w 0*w 1*w 2*w 3)/u^4 := by field_simp [hu] <;> ring
      _ = _ := by rw [hprod]

/-- Changing `du` to `dt/t` for `t=u⁻⁴` contributes the factor `-u/4`.
Together with the chart determinant this gives precisely the elliptic
coefficient in the paper, with the signed Vandermonde as square root. -/
theorem logarithmic_jacobian (w : Fin 4 → ℂ) (u x y : ℂ) (hu : u ≠ 0) :
    (-u/4)*(Type4Chart.jac x y u).det/Type4Chart.colorVand w =
      (1+y+3*Type4Chart.chartT u)/(2*Type4Chart.colorVand (fun j => w j/u)) := by
  rw [Type4Chart.jac_det x y u hu, Type4Chart.vand_normalize w u hu]
  by_cases h : Type4Chart.colorVand (fun j => w j/u) = 0
  · simp [h]
  · field_simp [hu,h] <;> ring

open RowSpectrum RegularSpectrum in
/-- The quadruple-eigenvalue summand, including its volume change, matches
the weight `t⁻ⁿ/4` and the normalized quartic amplitude. -/
theorem weighted_summand (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ j, l j^4 = e2 w*l j^2+2*e3 w*l j+3*e4 w) (hprod : e4 w=1)
    (hd : disc (e2 w) (e3 w) ≠ 0) (i : Fin 4) (n : ℕ) :
    let u := l i
    let x := Type4Chart.chartX w u
    let y := Type4Chart.chartY w u
    let t := Type4Chart.chartT u
    let s := Type4Chart.colorVand (fun j => w j/u)
    (-u/4)*(Type4Chart.jac x y u).det/Type4Chart.colorVand w *
      amplitude w l i^4 * u^(4*n) =
      (1/(4*t^n))*(((x+2-y-2*t)^4)/(2*(1+y+3*t))^3/s) := by
  let u := l i
  let x := Type4Chart.chartX w u
  let y := Type4Chart.chartY w u
  let t := Type4Chart.chartT u
  let s := Type4Chart.colorVand (fun j => w j/u)
  have hu : u ≠ 0 := by
    intro h
    have hr' := hr i
    change u^4 = e2 w*u^2 + 2*e3 w*u + 3*e4 w at hr'
    rw [h,hprod] at hr'
    norm_num at hr'
  have ht : t ≠ 0 := by simp [t, Type4Chart.chartT, hu]
  have hp : u^(4*n) = 1/t^n := by simp [t, Type4Chart.chartT, one_div, inv_pow, pow_mul]
  change (-u/4)*(Type4Chart.jac x y u).det/Type4Chart.colorVand w*amplitude w l i^4*u^(4*n) =
    (1/(4*t^n))*((x+2-y-2*t)^4/(2*(1+y+3*t))^3/s)
  rw [logarithmic_jacobian w u x y hu, Type4Chart.amplitude_chart w l hl hr hprod hd i, hp]
  change ((1+y+3*t)/(2*s))*((x+2-y-2*t)/(2*(1+y+3*t)))^4*(1/t^n) = _
  by_cases hH : 1+y+3*t = 0
  · simp [hH]
  · by_cases hs : s = 0
    · simp [hs]
    · field_simp [hH,hs,ht] <;> ring

end P10_A264947.Type4
