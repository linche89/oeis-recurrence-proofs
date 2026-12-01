import P10_A264947.Type211Amplitude
import P10_A264947.GridNormalize
import P10_A264947.GridRingCheck

/-! The six connections of the type-211 elliptic chart, with their original
transverse primitives in the Hermite certificate's coordinates (X,z,t), r=-3t. -/
namespace P10_A264947.Type211.Connection
open Grid

open Lean Elab Term in
elab "type211_connections%" : term => do
  let some dir := (System.FilePath.mk (← readThe Lean.Core.Context).fileName).parent
    | throwError "missing source directory"
  let script := dir / ".." / ".." / "code" / "lean_gen" / "read_type211_connection.py"
  let out ← IO.Process.output { cmd := "python", args := #[script.toString] }
  if out.exitCode != 0 then throwError "type-211 connection reader failed: {out.stderr}"
  return mkStrLit out.stdout

private def monomial (s : String) : Expr :=
  let a := s.splitOn ","
  .mul (.const ((a.getD 0 "").toInt!))
    (.mul (.pow (.var .X) ((a.getD 1 "").toNat!))
      (.mul (.pow (.var .y) ((a.getD 2 "").toNat!)) (.pow (.var .t) ((a.getD 3 "").toNat!))))

private def data : Array Expr :=
  ((((type211_connections% : String).splitOn "\n").filter (·.trimAscii.toString != "")).map fun row =>
    (row.trimAscii.toString.splitOn " ").foldl (fun acc term => .add acc (monomial term)) (.const 0)).toArray

def poleProduct : Expr := data[0]!
def rootRatio : Expr := .mul (.const (-3)) (.var .t)
def scale (a : Fin 2) : Expr :=
  if a=0 then .mul (.const 4) rootRatio else .mul (.const 2) (.pow rootRatio 3)
def denominator (a : Fin 2) : Expr := .mul (scale a) poleProduct
def numerator (a : Fin 2) (i : Fin 3) : Expr := data[1+2*(3*a.val+i.val)]!
def primitive (a : Fin 2) (i : Fin 3) : Expr := data[2+2*(3*a.val+i.val)]!
def direction (a : Fin 2) := if a=0 then Axis.y else Axis.t

private def specialized : List Mono → Expr
  | [] => .const 0
  | a::ls => .add (.mul (.mul (.const a.1) (.pow (.var .y) a.2.1))
                  (.pow rootRatio a.2.2)) (specialized ls)

def chartCoeff (i : ℕ) := specialized (coefficientRow i)

def delta : Expr :=
  let x := Expr.var Axis.X
  .add (chartCoeff 0) (.mul x (.add (chartCoeff 1) (.mul x (.add (chartCoeff 2)
    (.mul x (.add (chartCoeff 3) (.mul x (chartCoeff 4))))))))

private theorem specialized_eval {R : Type*} [Field R] (v : Axis → R) (l : List Mono) :
    (specialized l).eval v = val (-3*v .t) (v .y) l := by
  induction l with
  | nil => simp [specialized, Expr.eval, val]
  | cons a l ih => simp [specialized, Expr.eval, rootRatio, val, ih]

theorem chartCoeff_eval {R : Type*} [Field R] (v : Axis → R) (i : ℕ) :
    (chartCoeff i).eval v = chartAt (-3*v .t) (v .y) i := specialized_eval v _

theorem delta_eval {R : Type*} [Field R] (v : Axis → R) :
    delta.eval v = discriminant (v .X) (-3*v .t) (v .y) := by
  simp only [delta, Expr.eval, chartCoeff_eval, discriminant, quartic, discCoeff]

private def residual (a : Fin 2) (i : Fin 3) : Expr :=
  let M := primitive a i
  .add (.add
    (.neg (.mul (.pow (.var .X) i.val) (.mul (delta.differentiate (direction a)) (denominator a))))
    (.neg (.mul (.const 2) (.mul (numerator a i) delta))))
    (.add (.neg (.mul (.const 2) (.mul (M.differentiate .X) delta)))
      (.mul M (delta.differentiate .X)))

private theorem checks : ∀ (a : Fin 2) (i : Fin 3),
    (residual a i).tidy.normZero = true ∧
    ((denominator a).differentiate .X).tidy.normZero = true := by native_decide

theorem connection_cleared {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (a : Fin 2) (i : Fin 3) (v : Axis → R) (Dx Du : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j) = if j = direction a then 1 else 0) :
    let D := delta.eval v
    let den := (denominator a).eval v
    let M := (primitive a i).eval v
    Dx den = 0 ∧
      -(v .X ^ i.val * (Du D * den)) - 2*((numerator a i).eval v*D) -
        2*(Dx M * D) + M*Dx D = 0 := by
  obtain ⟨hp, hd⟩ := checks a i
  constructor
  · rw [Expr.deriv_eval Dx v .X hx]
    simpa only [Expr.eval_tidy] using Expr.normZero_sound _ hd v
  · have h := Expr.normZero_sound _ hp v
    rw [Expr.eval_tidy] at h
    simp only [residual, Expr.eval, ← Expr.deriv_eval Du v _ hu, ← Expr.deriv_eval Dx v _ hx] at h
    push_cast at h
    linear_combination h

/-- The derivative of each elliptic basis differential is the archived
connection plus the derivative of its displayed X-primitive. -/
theorem elliptic_connection {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (a : Fin 2) (i : Fin 3) (v : Axis → R) (Dx Du : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j) = if j = direction a then 1 else 0)
    (s : R) (hs : s^2 = discriminant (v .X) (-3*v .t) (v .y)) (hne : s ≠ 0)
    (hden : (denominator a).eval v ≠ 0) :
    Du ((v .X)^i.val / s) =
      ((numerator a i).eval v / (denominator a).eval v) / s +
      Dx (((primitive a i).eval v / (denominator a).eval v) / s) := by
  rw [← delta_eval] at hs
  obtain ⟨hxd, he⟩ := connection_cleared a i v Dx Du hx hu
  have hsx := congrArg Dx hs
  have hsu := congrArg Du hs
  simp only [Derivation.leibniz_pow, smul_eq_mul, Nat.reduceSub, pow_one, two_nsmul] at hsx hsu
  have hux : Du (v .X) = 0 := by
    rw [hu]
    by_cases ha : a=0 <;> simp [direction, ha]
  have hup : Du ((v .X)^i.val) = 0 := by simp [hux]
  simp only [Derivation.leibniz_div, smul_eq_mul, hup, hxd, mul_zero, zero_sub, sub_zero]
  rw [← hsx, ← hsu, ← hs] at he
  have hscaled : -(v .X^i.val * Du s) * (denominator a).eval v =
      (numerator a i).eval v * s + s * Dx ((primitive a i).eval v) -
        (primitive a i).eval v * Dx s := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:R) ≠ 0) hne)
    linear_combination he
  field_simp [hne,hden]
  linear_combination hscaled

end P10_A264947.Type211.Connection
