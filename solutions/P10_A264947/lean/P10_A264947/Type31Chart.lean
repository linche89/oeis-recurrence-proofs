import P10_A264947.EllipticConnection
import P10_A264947.Type211Hermite
import P10_A264947.Type4HermiteCalculus

/-! The original type-31 spectral chart, its six connection matrices and
the accompanying X-primitives, in the coordinates (X,r,t). -/
namespace P10_A264947.Type31
open Grid
open scoped Type211.Hermite

open Lean Elab Term in
elab "type31_chart%" : term => do
  let some dir := (System.FilePath.mk (← readThe Lean.Core.Context).fileName).parent
    | throwError "missing source directory"
  let script := dir / ".." / ".." / "code" / "lean_gen" / "read_type31_chart.py"
  let out ← IO.Process.output {cmd := "python", args := #[script.toString]}
  if out.exitCode != 0 then throwError "type-31 chart reader failed: {out.stderr}"
  return mkStrLit out.stdout

def x : Expr := .var .X
def r : Expr := .var .y
def t : Expr := .var .t

private def term (s : String) : Expr :=
  let a := s.splitOn ","
  Expr.const (a.getD 0 "").toInt! * x^(a.getD 1 "").toNat! *
    r^(a.getD 2 "").toNat! * t^(a.getD 3 "").toNat!

private def data : Array Expr :=
  ((((type31_chart% : String).splitOn "\n").filter (·.trimAscii.toString != "")).map fun row =>
    (row.trimAscii.toString.splitOn " ").foldl (fun acc word => acc+term word) 0).toArray

def coef (start i : ℕ) : Expr := if i<5 then data[start+i]! else 0
def packed (start : ℕ) : Expr :=
  let c := coef start
  c 0+x*(c 1+x*(c 2+x*(c 3+x*c 4)))
def ampDen := data[11]!
def model : Elliptic.Connection := ⟨packed 1,data[0]!,fun _ => 4*t,
  fun a i => data[12+2*(3*a.val+i.val)]!, fun a i => data[13+2*(3*a.val+i.val)]!⟩

def e := 1+r+r^2+3*t
def doubleF := -(1+r)*(r+3*t)
def jacNum := (r-1)*(r-3*t+2)*(2*r^2+r-3*t)
def b1Num := 2*x+4*e+3*doubleF+8*r*t
def b1Den := 8-4*e-2*doubleF
def brNum := 2*x*r^2+4*e*r+3*doubleF+8*t
def brDen := 8*r^3-4*e*r-2*doubleF
private def I2 := 2*e^2-3*x*doubleF+24*r*t
private def J4 := 288*e*r*t+18*x*e*doubleF-27*doubleF^2-108*x^2*r*t-8*e^3

private theorem archive : model.Checks ∧
    ((27*model.delta-(8*I2^3-J4^2)).tidy.normZero=true) ∧
    ((packed 6-jacNum*b1Num^3*brNum).tidy.normZero=true) ∧
    ((ampDen-2*r*b1Den^3*brDen).tidy.normZero=true) ∧
    ((coef 1 4 + 432*r^2*t^2).tidy.normZero=true) ∧
    (∀ i : Fin 5, (coef 1 i.val).bound .X=0 ∧ (coef 6 i.val).bound .X=0) ∧
    ampDen.bound .X=0 := by native_decide

theorem model_checks : model.Checks := archive.1

variable {R : Type*} [Field R] [CharZero R]

def colorDisc (X E F d : R) : R :=
  (4*(E^2-3*X*F+12*d)^3-(72*E*d+9*X*E*F-27*F^2-27*X^2*d-2*E^3)^2)/27

def discriminant (v : Axis → R) : R := colorDisc (v .X) (e.eval v) (doubleF.eval v/2) (v .y*v .t)

private theorem checked {R : Type*} [CommRing R] (v : Axis → R) (p q : Expr)
    (h : (p-q).tidy.normZero=true) : p.eval v=q.eval v := by
  simpa only [Expr.eval_tidy,Type211.Hermite.eval_sub,sub_eq_zero] using Expr.normZero_sound _ h v

theorem disc_spec (v : Axis → R) : model.delta.eval v = 16*discriminant v := by
  have h := checked v _ _ archive.2.1
  simp only [Type211.Hermite.eval_sub,Type211.Hermite.eval_pow,I2,J4,x,r,t,Expr.eval] at h
  unfold discriminant colorDisc
  linear_combination (1/27:R)*h

theorem color_roots (u v w z : R) :
    colorDisc (u+v+w+z) (u*v+u*w+u*z+v*w+v*z+w*z) (u*v*w+u*v*z+u*w*z+v*w*z) (u*v*w*z)
      = ((u-v)*(u-w)*(u-z)*(v-w)*(v-z)*(w-z))^2 := by
  unfold colorDisc
  ring

theorem two_roots (u v : R) :
    let E := 1+u+u^2+3*v
    let F := -(1+u)*(u+3*v)/2
    1-E-2*F-3*u*v=0 ∧ u^4-E*u^2-2*F*u-3*u*v=0 := by
  constructor <;> ring

theorem jacobian (u v : R) (hu : u≠0) (hv : v≠0) :
    let E := 1+u+u^2+3*v
    let F := -(1+u)*(u+3*v)/2
    4*v*((1+2*u-E/(2*u))*(-3*(1+u)/2-3*F/(4*v)) -
      (3-E/(2*v))*(-(1+2*u+3*v)/2-3*F/(4*u))) =
      (u-1)*(u-3*v+2)*(2*u^2+u-3*v)/(2*u) := by
  dsimp
  field_simp [hu,hv]
  ring

theorem elliptic_connection [Algebra ℚ R] (a : Fin 2) (i : Fin 3) (v : Axis → R)
    (Dx Du : Derivation ℚ R R) (hx : ∀ j, Dx (v j)=if j=Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j)=if j=Elliptic.direction a then 1 else 0)
    (s : R) (hs : s^2=discriminant v) (hne : s≠0) (hden : (model.den a).eval v≠0) :
    Du (v .X^i.val/s) = (model.numerator a i).eval v/(model.den a).eval v/s +
      Dx ((model.primitive a i).eval v/(model.den a).eval v/s) :=
  model.exact archive.1 a i v Dx Du hx hu s 16 (by rw [hs,disc_spec]; norm_num) (by norm_num) hne hden

/-- J b₁³ bᵣ in the normalization of the relative spectral form. Each mode
ratio is written with doubled numerator and doubled denominator. -/
def spectralWeight (v : Axis → R) : R :=
  jacNum.eval v/(2*v .y) * (b1Num.eval v/b1Den.eval v)^3 * (brNum.eval v/brDen.eval v)

theorem amplitude_value (v : Axis → R) : spectralWeight v = (packed 6).eval v/ampDen.eval v := by
  have hn := checked v _ _ archive.2.2.1
  have hd := checked v _ _ archive.2.2.2.1
  simp only [Type211.Hermite.eval_pow,r,Expr.eval] at hn hd
  rw [hn,hd,spectralWeight]
  ring

def discCoeff (v : Axis → R) (i : ℕ) := (coef 1 i).eval v/16
def ampCoeff (v : Axis → R) (i : ℕ) := (coef 6 i).eval v/ampDen.eval v

omit [CharZero R] in
theorem packed_eval (v : Axis → R) (j : ℕ) :
    (packed j).eval v = Type211.quartic (v .X) (fun i => (coef j i).eval v) := rfl

theorem spectral_amplitude_exact [Algebra ℚ R] (v : Axis → R) (s : R) (Dx : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j)=if j=Axis.X then 1 else 0)
    (hs : s^2=discriminant v) (hne : s≠0) (hr : v .y≠0) (ht : v .t≠0) :
    spectralWeight v/s = Type211.reduced (v .X) (discCoeff v) (ampCoeff v)/s +
      Dx (Type211.primitive (v .X) (discCoeff v) (ampCoeff v)*s) := by
  obtain ⟨_,_,_,_,hl,hc,hh⟩ := archive
  have hcoef (j i : ℕ) (ho : j=1 ∨ j=6) : Dx ((coef j i).eval v)=0 := by
    by_cases hi : i<5
    · rcases ho with rfl|rfl
      · exact Type4.x_constant v Dx hx _ (hc ⟨i,hi⟩).1
      · exact Type4.x_constant v Dx hx _ (hc ⟨i,hi⟩).2
    · simp [coef,hi,Expr.eval]
  have hd (i : ℕ) : Dx (discCoeff v i)=0 := by
    simp [discCoeff,Derivation.leibniz_div,hcoef 1 i (Or.inl rfl),Type211.deriv_numeral]
  have ha (i : ℕ) : Dx (ampCoeff v i)=0 := by
    simp [ampCoeff,Derivation.leibniz_div,hcoef 6 i (Or.inr rfl),Type4.x_constant v Dx hx _ hh]
  have he := Expr.normZero_sound _ hl v
  simp only [Expr.eval_tidy,Type211.Hermite.eval_pow,r,t,Expr.eval] at he
  have hd4 : discCoeff v 4≠0 := by
    apply div_ne_zero _ (by norm_num)
    intro hz
    rw [hz,zero_add] at he
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hr)) (pow_ne_zero _ ht) he
  have hdelta := disc_spec v
  change (packed 1).eval v=16*discriminant v at hdelta
  rw [packed_eval] at hdelta
  have hroot : s^2 = Type211.quartic (v .X) (discCoeff v) := by
    rw [hs]
    simp only [Type211.quartic,discCoeff] at *
    linear_combination -(1/16:R)*hdelta
  have ea := Type211.quartic_exact (v .X) s (discCoeff v) (ampCoeff v) Dx (by simp [hx]) hd ha hd4 hroot hne
  rw [amplitude_value,packed_eval]
  convert ea using 2
  simp only [Type211.quartic,ampCoeff]
  ring

end P10_A264947.Type31
