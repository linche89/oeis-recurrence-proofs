import P10_A264947.RegularSpectrum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Normalized coordinates for the type-4 period of the paper. -/
namespace P10_A264947.Type4Chart
open RowSpectrum RegularSpectrum Matrix Finset

noncomputable def chartX (w : Fin 4 → ℂ) (u : ℂ) := e1 w / u
noncomputable def chartY (w : Fin 4 → ℂ) (u : ℂ) := e3 w / u^3
noncomputable def chartT (u : ℂ) := 1 / u^4

theorem e2_chart (e f u : ℂ) (hu : u ≠ 0) (h : u^4=e*u^2+2*f*u+3) :
    e=u^2*(1-2*(f/u^3)-3*(1/u^4)) := by
  field_simp [hu]
  linear_combination -h

private lemma root_ne {e f u : ℂ} (h : u^4=e*u^2+2*f*u+3) : u ≠ 0 := by
  rintro rfl
  norm_num at h

/-- In these coordinates the spectral amplitude is the one used in h₄. -/
theorem amplitude_chart (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w) (hn : e4 w=1)
    (hd : disc (e2 w) (e3 w) ≠ 0) (i : Fin 4) :
    amplitude w l i = (chartX w (l i)+2-chartY w (l i)-2*chartT (l i)) /
      (2*(1+chartY w (l i)+3*chartT (l i))) := by
  let u := l i
  have h : u^4=e2 w*u^2+2*e3 w*u+3 := by simpa only [hn,mul_one,u] using hr i
  have hu := root_ne h
  let x := chartX w u
  let y := chartY w u
  let t := chartT u
  have he := e2_chart _ _ _ hu h
  have hder : 4*u^3-2*e2 w*u-2*e3 w = 2*u^3*(1+y+3*t) := by
    rw [he]
    dsimp [y,t,chartY,chartT]
    field_simp [hu]
    ring
  have hfactor : 1+y+3*t ≠ 0 := by
    intro hz
    have hb := bezout_root _ _ _ h
    rw [hder, hz, mul_zero, mul_zero] at hb
    exact hd hb.symm
  have hnum : e1 w*u^3+2*e2 w*u^2+3*e3 w*u+4*e4 w = u^4*(x+2-y-2*t) := by
    rw [he, hn]
    dsimp [x,y,t,chartX,chartY,chartT]
    field_simp [hu]
    ring
  rw [amplitude, modes, rootDen_derivative w l hl hr]
  change (e1 w*u^3+2*e2 w*u^2+3*e3 w*u+4*e4 w)/(4*u^3-2*e2 w*u-2*e3 w)/u =
    (x+2-y-2*t)/(2*(1+y+3*t))
  rw [hnum,hder]
  field_simp [hu,hfactor]

/-- Jacobian of (X,y,u) ↦ (uX,u²(1−2y)−3/u²,u³y). -/
noncomputable def jac (x y u : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![
  u, 0, x;
  0, -2*u^2, 2*u*(1-2*y)+6/u^3;
  0, u^3, 3*u^2*y]

theorem jac_det (x y u : ℂ) (hu : u ≠ 0) :
    (jac x y u).det = -2*u^5*(1+y+3*chartT u) := by
  simp [jac, Matrix.det_fin_three,chartT]
  field_simp [hu]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Differentiation along any real parameter gives exactly the three rows of
the Jacobian. This applies to curves in the angular variables of the torus. -/
theorem chart_tangent (x y u : ℝ → ℂ) (s : ℝ) (a b c : ℂ)
    (hx : HasDerivAt x a s) (hy : HasDerivAt y b s) (hu : HasDerivAt u c s) (hne : u s ≠ 0) :
    HasDerivAt (fun z => u z*x z) (u s*a+x s*c) s ∧
    HasDerivAt (fun z => (u z)^2*(1-2*y z)-3/(u z)^2)
      ((-2*(u s)^2)*b+(2*u s*(1-2*y s)+6/(u s)^3)*c) s ∧
    HasDerivAt (fun z => (u z)^3*y z) ((u s)^3*b+3*(u s)^2*y s*c) s := by
  refine ⟨?_,?_,?_⟩
  · rw [show u s*a+x s*c = c*x s+u s*a by ring]
    exact hu.mul hx
  · have ha := ((hu.fun_pow 2).mul ((hasDerivAt_const s (1:ℂ)).sub (hy.const_mul 2))).sub
      ((hasDerivAt_const s (3:ℂ)).div (hu.fun_pow 2) (pow_ne_zero _ hne))
    have he : (2*u s*c*(1-2*y s) + (u s)^2*(0-2*b) -
        (0*(u s)^2-3*(2*u s*c))/((u s)^2)^2) =
        (-2*(u s)^2)*b+(2*u s*(1-2*y s)+6/(u s)^3)*c := by
      field_simp [hne]
      ring
    rw [← he]
    simpa only [Nat.reduceSub, pow_one, Pi.sub_def, Pi.mul_def, Pi.div_def, Nat.cast_ofNat] using! ha
  · rw [show (u s)^3*b+3*(u s)^2*y s*c = 3*(u s)^2*c*y s+(u s)^3*b by ring]
    simpa only [Nat.reduceSub, Nat.cast_ofNat, Pi.mul_def] using! (hu.fun_pow 3).mul hy

/-- The signed square root used in the normalized chart is the Vandermonde
of the normalized colors, so no square-root branch is needed. -/
def colorVand {K : Type*} [CommRing K] (w : Fin 4 → K) :=
  (w 0-w 1)*(w 0-w 2)*(w 0-w 3)*(w 1-w 2)*(w 1-w 3)*(w 2-w 3)

theorem vand_normalize (w : Fin 4 → ℂ) (u : ℂ) (hu : u ≠ 0) :
    colorVand w = u^6*colorVand (fun i => w i/u) := by
  unfold colorVand
  field_simp [hu]

/-- The logarithmic torus volume is carried to dA ∧ dE ∧ dF with this
determinant. In each column the fourth color varies inversely to the chosen color. -/
theorem torus_jac_det (w : Fin 4 → ℂ) :
    (!![w 0-w 3, w 1-w 3, w 2-w 3;
        (w 0-w 3)*(w 1+w 2), (w 1-w 3)*(w 0+w 2), (w 2-w 3)*(w 0+w 1);
        (w 0-w 3)*w 1*w 2, (w 1-w 3)*w 0*w 2, (w 2-w 3)*w 0*w 1] :
        Matrix (Fin 3) (Fin 3) ℂ).det = colorVand w := by
  simp [Matrix.det_fin_three, colorVand]
  ring!

end P10_A264947.Type4Chart
