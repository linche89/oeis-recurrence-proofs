import P10_A264947.Type4Connection
import P10_A264947.GridRingCheck
import Mathlib.Algebra.BigOperators.Field

/-! Polynomial identities for the archived type-4 Hermite reduction in y.
Each form consists of three polynomials in y,t with a common denominator in t.
The coefficient of X^i multiplies the elliptic basis element X^i/√Δ. -/
namespace P10_A264947.Type4.Hermite
open Grid

open Lean Elab Term in
elab "type4_hermite_data%" : term => do
  let some dir := (System.FilePath.mk (← readThe Lean.Core.Context).fileName).parent
    | throwError "missing source directory"
  let script := dir / ".." / ".." / "code" / "lean_gen" / "read_type4_forms.py"
  let out ← IO.Process.output { cmd := "python", args := #[script.toString] }
  if out.exitCode != 0 then throwError "type-4 Hermite reader failed: {out.stderr}"
  return mkStrLit out.stdout

local instance : Add Expr := ⟨Expr.add⟩
local instance : Mul Expr := ⟨Expr.mul⟩
local instance : Neg Expr := ⟨Expr.neg⟩
local instance : Sub Expr := ⟨fun p q => p + -q⟩
local instance : Pow Expr ℕ := ⟨Expr.pow⟩
local instance (n : ℕ) : OfNat Expr n := ⟨.const n⟩

private def tbl := (((type4_hermite_data% : String).splitOn "\n").filter
  (·.trimAscii.toString != "")).toArray
private def x : Expr := .var .X
private def y : Expr := .var .y
private def t : Expr := .var .t

section Evaluation
variable {R : Type*} [CommRing R] (v : Axis → R) (p q : Expr)
@[simp] theorem eval_expr_add : (p+q).eval v = p.eval v + q.eval v := rfl
@[simp] theorem eval_expr_mul : (p*q).eval v = p.eval v * q.eval v := rfl
@[simp] theorem eval_expr_sub : (p-q).eval v = p.eval v - q.eval v := by
  change p.eval v + -q.eval v = _
  rw [sub_eq_add_neg]
@[simp] theorem eval_expr_pow (n : ℕ) : (p^n).eval v = (p.eval v)^n := rfl
@[simp] theorem eval_expr_nat (n : ℕ) : (OfNat.ofNat n : Expr).eval v = (n : R) :=
  Int.cast_natCast n
@[simp] theorem eval_chart_x : x.eval v = v .X := rfl
@[simp] theorem eval_chart_y : y.eval v = v .y := rfl
@[simp] theorem eval_chart_t : t.eval v = v .t := rfl
end Evaluation
private def tPoly (str : String) : Expr :=
  (str.splitOn ",").foldr (fun c acc => .const c.toInt! + t*acc) 0
private def polynomial (i : ℕ) : Expr :=
  ((tbl[i]!).trimAscii.toString.splitOn ";").foldr (fun c acc => tPoly c + y*acc) 0

def poleProduct : Expr :=
  (y+3*t+1)*(y^2+4*t*y+4*t^2-4*t)*(y^2+12*t*y+36*t^2-4*t)*
    (8*y^3+(36*t-1)*y^2+(54*t^2-30*t)*y+27*t^3+18*t^2+3*t)

structure Form where
  coeffs : Fin 3 → Expr
  den : Expr
  pole : ℕ

private def form (index : ℕ) : Form :=
  ⟨fun i => polynomial (4*index+1+i.val), polynomial (4*index), if index=0 then 2 else 1⟩

def initialPrimitive := form 0
def reduced (k : ℕ) := form (2*k+1)
def primitive (k : ℕ) := form (2*k+2)

def Form.pack (f : Form) : Expr := f.coeffs 0 + x*(f.coeffs 1 + x*f.coeffs 2)

structure Fraction where
  num : Expr
  den : Expr

def Form.fraction (f : Form) : Fraction := ⟨f.pack, f.den*poleProduct^f.pole⟩

def Fraction.value {R : Type*} [Field R] (v : Axis → R) (f : Fraction) :=
  f.num.eval v / f.den.eval v

def commonScale (a : Fin 2) : Expr := if a=0 then 1 else 2*t
def rowScale (a : Fin 2) (i : Fin 3) : Expr := if a=1 ∧ i.val<2 then t else 1
def connectionNum (a : Fin 2) (i : Fin 3) := rowScale a i * (connection a i).numerator

private def connectionProduct (a : Fin 2) (f : Form) : Expr :=
  f.coeffs 0*connectionNum a 0 + f.coeffs 1*connectionNum a 1 + f.coeffs 2*connectionNum a 2

/-- Relative derivative of the represented elliptic form, modulo an X derivative.
The common denominator of the three connection entries is G for y and 2tG for t. -/
def covariant (a : Fin 2) (f : Form) : Fraction :=
  let G := poleProduct
  let W := commonScale a
  let d := f.den
  let u := direction a
  let N := f.pack
  ⟨W*G*(N.differentiate u*d - N*d.differentiate u) -
      W*(.const f.pole)*N*d*G.differentiate u + d*connectionProduct a f,
    W*d^2*G^(f.pole+1)⟩

/-- The quadratic representative of the original chart amplitude divided by H³.
The factor 24 d₄² clears both the cubic and quartic monomial reductions. -/
def raw : Fraction :=
  let c := 2-y-2*t
  let H := 2*(1+y+3*t)
  let d := deltaCoeff
  let A := d 1 + 2*d 2*x + 3*d 3*x^2
  ⟨24*(d 4)^2*(c^4+4*c^3*x+6*c^2*x^2) - 24*d 4*c*A -
      d 4*(8*d 0+12*d 1*x+16*d 2*x^2) + 5*d 3*A,
    24*(d 4)^2*H^3⟩

private def difference (a b c : Fraction) : Expr :=
  a.num*b.den*c.den - b.num*a.den*c.den - c.num*a.den*b.den

private theorem difference_sound {R : Type*} [Field R] (v : Axis → R) (a b c : Fraction)
    (hp : (difference a b c).tidy.normZero = true)
    (ha : a.den.eval v ≠ 0) (hb : b.den.eval v ≠ 0) (hc : c.den.eval v ≠ 0) :
    a.value v = b.value v + c.value v := by
  have eq := ((difference a b c).tidy).normZero_sound hp v
  rw [Expr.eval_tidy] at eq
  change a.num.eval v*b.den.eval v*c.den.eval v + -(b.num.eval v*a.den.eval v*c.den.eval v) +
    -(c.num.eval v*a.den.eval v*b.den.eval v) = 0 at eq
  unfold Fraction.value
  field_simp [ha,hb,hc]
  linear_combination eq

def relation (k : Fin 7) : Fraction × Fraction × Fraction :=
  if k.val=0 then (raw, (reduced 0).fraction, covariant 0 initialPrimitive)
  else (covariant 1 (reduced (k.val-1)), (reduced k.val).fraction, covariant 0 (primitive (k.val-1)))

private theorem reduction_checks : ∀ k : Fin 7,
    (difference (relation k).1 (relation k).2.1 (relation k).2.2).tidy.normZero = true := by
  native_decide

theorem reduction_identity {R : Type*} [Field R] (v : Axis → R) (k : Fin 7)
    (ha : (relation k).1.den.eval v ≠ 0) (hb : (relation k).2.1.den.eval v ≠ 0)
    (hc : (relation k).2.2.den.eval v ≠ 0) :
    (relation k).1.value v = (relation k).2.1.value v + (relation k).2.2.value v :=
  difference_sound v _ _ _ (reduction_checks k) ha hb hc

private theorem connection_scales : ∀ a : Fin 2, ∀ i : Fin 3,
    (rowScale a i*(connection a i).denominator - commonScale a*poleProduct).tidy.normZero=true := by
  native_decide

theorem connection_scale {R : Type*} [CommRing R] (v : Axis → R) (a : Fin 2) (i : Fin 3) :
    (rowScale a i).eval v * (connection a i).denominator.eval v =
      (commonScale a).eval v * poleProduct.eval v := by
  have h := Expr.normZero_sound _ (connection_scales a i) v
  rw [Expr.eval_tidy] at h
  change (rowScale a i).eval v * (connection a i).denominator.eval v +
    -((commonScale a).eval v * poleProduct.eval v) = 0 at h
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h)

def operatorRow (k : Fin 7) : Expr := polynomial (56+k.val)
def finalDen : Expr := polynomial 63
def finalWeight (i : ℕ) : Expr := polynomial (64+i)

/-- The six primitives in the final row are 1, y, y² on basis vector zero,
1, y on basis vector one, and 1 on basis vector two. -/
def basisIndex (k : Fin 6) : Fin 3 := if k.val<3 then 0 else if k.val<5 then 1 else 2
def basisPower (k : Fin 6) : ℕ := if k.val<3 then k.val else if k.val<5 then k.val-3 else 0

def finalBasis (k : Fin 6) : Expr :=
  let i := basisIndex k
  let p := y^(basisPower k)
  p.differentiate .y * x^i.val * poleProduct + p * connectionNum 0 i

private def exprSum : (n : ℕ) → (Fin n → Expr) → Expr
  | 0, _ => 0
  | n+1, f => f 0 + exprSum n (fun k => f k.succ)

private theorem exprSum_eval {R : Type*} [CommRing R] (v : Axis → R) (n : ℕ) (f : Fin n → Expr) :
    (exprSum n f).eval v = ∑ k, (f k).eval v := by
  induction n with
  | zero => simp [exprSum, Expr.eval]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact congrArg ((f 0).eval v + ·) (ih _)

def finalResidual : Expr :=
  exprSum 7 (fun k => finalWeight k.val * (reduced k.val).pack) +
    exprSum 6 (fun k => finalWeight (7+k.val) * finalBasis k)

private theorem finalChecks :
    finalResidual.tidy.normZero = true ∧ ∀ k : Fin 7,
      (finalWeight k.val*(reduced k.val).den - finalDen*operatorRow k).tidy.normZero=true := by
  native_decide

theorem final_residual_zero {R : Type*} [CommRing R] (v : Axis → R) :
    finalResidual.eval v = 0 := by
  simpa only [Expr.eval_tidy] using Expr.normZero_sound _ finalChecks.1 v

theorem final_weight_spec {R : Type*} [CommRing R] (v : Axis → R) (k : Fin 7) :
    (finalWeight k.val).eval v * (reduced k.val).den.eval v =
      finalDen.eval v * (operatorRow k).eval v := by
  have h := Expr.normZero_sound _ (finalChecks.2 k) v
  rw [Expr.eval_tidy] at h
  change (finalWeight k.val).eval v * (reduced k.val).den.eval v +
    -(finalDen.eval v * (operatorRow k).eval v) = 0 at h
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h)

/-- The actual seven ordinary differential coefficients applied to the reduced
forms cancel the six terminal y-derivative terms. -/
theorem terminal_identity {R : Type*} [Field R] (v : Axis → R)
    (hD : finalDen.eval v ≠ 0) (hG : poleProduct.eval v ≠ 0)
    (hf : ∀ k : Fin 7, (reduced k.val).den.eval v ≠ 0) :
    (∑ k : Fin 7, (operatorRow k).eval v * (reduced k.val).fraction.value v) +
      (∑ k : Fin 6, (finalWeight (7+k.val)).eval v / finalDen.eval v *
        ((finalBasis k).eval v / poleProduct.eval v)) = 0 := by
  have hz := final_residual_zero v
  change (exprSum 7 _).eval v + (exprSum 6 _).eval v = 0 at hz
  simp only [exprSum_eval] at hz
  have hscaled := congrArg (fun z : R => z/(finalDen.eval v*poleProduct.eval v)) hz
  rw [zero_div, add_div, Finset.sum_div, Finset.sum_div] at hscaled
  rw [← hscaled]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro k _
    have e := final_weight_spec v k
    have h := hf k
    have p : (reduced k.val).pole = 1 := by simp [reduced, form]
    change (operatorRow k).eval v * ((reduced k.val).pack.eval v /
      ((reduced k.val).den.eval v * poleProduct.eval v ^ (reduced k.val).pole)) =
      (finalWeight k.val).eval v * (reduced k.val).pack.eval v / _
    rw [p, pow_one]
    field_simp [hD,hG,h]
    linear_combination -(reduced k.val).pack.eval v * e
  · apply Finset.sum_congr rfl
    intro k _
    change _ = (finalWeight (7+k.val)).eval v * (finalBasis k).eval v /
      (finalDen.eval v*poleProduct.eval v)
    ring

end P10_A264947.Type4.Hermite
