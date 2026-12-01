import Lean.Elab.Term
import P10_A264947.GridNormalize
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The six elliptic connection equations of the type-4 spectral chart,
decoded from the original discriminant, connection rows and exact primitives. -/
namespace P10_A264947.Type4
open Grid

open Lean Elab Term in
elab "elliptic_connection_data%" : term => do
  let some dir := (System.FilePath.mk (← readThe Lean.Core.Context).fileName).parent
    | throwError "missing source directory"
  let script := dir / ".." / ".." / "code" / "lean_gen" / "read_type4_connection.py"
  let out ← IO.Process.output { cmd := "python", args := #[script.toString] }
  if out.exitCode != 0 then throwError "type-4 connection reader failed: {out.stderr}"
  return mkStrLit out.stdout

private def textTable : String := elliptic_connection_data%

private def monomial (s : String) : Expr :=
  let a := s.splitOn ","
  .mul (.const ((a.getD 0 "").toInt!))
    (.mul (.pow (.var .X) ((a.getD 1 "").toNat!))
      (.mul (.pow (.var .y) ((a.getD 2 "").toNat!)) (.pow (.var .t) ((a.getD 3 "").toNat!))))

private def chartData : Array Expr :=
  (((textTable.splitOn "\n").filter (·.trimAscii.toString != "")).map fun row =>
    (row.trimAscii.toString.splitOn " ").foldl (fun acc term => .add acc (monomial term)) (.const 0)).toArray

def delta := chartData[0]!

/-- Coefficient of `X^j` in the archived discriminant, as a polynomial in `y,t`. -/
def deltaCoeff (j : ℕ) : Expr :=
  let row := (textTable.splitOn "\n").headD ""
  (row.trimAscii.toString.splitOn " ").foldl (fun acc token =>
    let c := token.splitOn ","
    if (c.getD 1 "").toNat! = j then
      .add acc (.mul (.const ((c.getD 0 "").toInt!))
        (.mul (.pow (.var .y) ((c.getD 2 "").toNat!)) (.pow (.var .t) ((c.getD 3 "").toNat!))))
    else acc) (.const 0)

structure ConnectionRow where
  denominator : Expr
  numerator : Expr
  primitive : Expr

def connection (a : Fin 2) (i : Fin 3) : ConnectionRow :=
  let ix := 1+3*(3*a.val+i.val)
  ⟨chartData[ix]!, chartData[ix+1]!, chartData[ix+2]!⟩

def direction (a : Fin 2) := if a.val = 0 then Axis.y else Axis.t

private def identityRow (a : Fin 2) (i : Fin 3) : Expr :=
  let ⟨den, num, prim⟩ := connection a i
  .add (.add
    (.neg (.mul (.pow (.var .X) i.val) (.mul (delta.differentiate (direction a)) den)))
    (.neg (.mul (.const 2) (.mul num delta))))
    (.add (.neg (.mul (.const 2) (.mul (prim.differentiate .X) delta)))
      (.mul prim (delta.differentiate .X)))

def GridZero (p : Expr) : Prop :=
  ∀ i : Fin (p.bound .X+1), ∀ j : Fin (p.bound .y+1), ∀ k : Fin (p.bound .t+1),
    p.eval (coords (i.val : ℤ) j.val k.val) = 0

instance (p : Expr) : Decidable (GridZero p) := by unfold GridZero; infer_instance

private theorem connection_samples : ∀ a : Fin 2, ∀ i : Fin 3,
    GridZero (identityRow a i).tidy ∧ GridZero ((connection a i).denominator.differentiate .X).tidy := by
  native_decide

theorem eval_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p : Expr) (hp : GridZero p) (v : Axis → R) : p.eval v = 0 := by
  have he : coords (v .X) (v .y) (v .t) = v := by funext j; cases j <;> rfl
  simpa only [he] using Expr.zero_of_grid p hp (v .X) (v .y) (v .t)

/-- Denominators of the connection and primitive are independent of X,
and the cleared numerator of the exact differential vanishes in the full
characteristic-zero field, for every chart point. -/
theorem connection_cleared {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (a : Fin 2) (i : Fin 3) (v : Axis → R) (Dx Du : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j) = if j = direction a then 1 else 0) :
    let c := connection a i
    let D := delta.eval v
    let den := c.denominator.eval v
    let M := c.primitive.eval v
    Dx den = 0 ∧
      -(v .X ^ i.val * (Du D * den)) - 2*(c.numerator.eval v*D) -
        2*(Dx M * D) + M*Dx D = 0 := by
  obtain ⟨hp, hd⟩ := connection_samples a i
  constructor
  · rw [Expr.deriv_eval Dx v .X hx]
    simpa only [Expr.eval_tidy] using eval_zero _ hd v
  · have h := eval_zero _ hp v
    rw [Expr.eval_tidy] at h
    simp only [identityRow, Expr.eval, ← Expr.deriv_eval Du v _ hu, ← Expr.deriv_eval Dx v _ hx] at h
    push_cast at h
    linear_combination h

/-- In an elliptic chart `s² = Δ`, differentiating the ith differential
`X^i/s` gives the archived connection row plus the X-derivative of its
archived primitive. Both parameters and all three basis rows are covered. -/
theorem elliptic_connection {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (a : Fin 2) (i : Fin 3) (v : Axis → R) (Dx Du : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j) = if j = direction a then 1 else 0)
    (s : R) (hs : s^2 = delta.eval v) (hne : s ≠ 0)
    (hden : (connection a i).denominator.eval v ≠ 0) :
    let c := connection a i
    Du ((v .X)^i.val / s) =
      (c.numerator.eval v / c.denominator.eval v) / s +
      Dx ((c.primitive.eval v / c.denominator.eval v) / s) := by
  obtain ⟨hxd, he⟩ := connection_cleared a i v Dx Du hx hu
  have hsx := congrArg Dx hs
  have hsu := congrArg Du hs
  simp only [Derivation.leibniz_pow, smul_eq_mul, Nat.reduceSub, pow_one, two_nsmul] at hsx hsu
  have hux : Du (v .X) = 0 := by rw [hu]; simp [direction]; split <;> decide
  have hup : Du ((v .X)^i.val) = 0 := by simp [hux]
  dsimp only at *
  simp only [Derivation.leibniz_div, smul_eq_mul, hup, hxd, mul_zero, zero_sub, sub_zero]
  rw [← hsx, ← hsu, ← hs] at he
  have hscaled : -(v .X^i.val * Du s) * (connection a i).denominator.eval v =
      (connection a i).numerator.eval v * s + s * Dx ((connection a i).primitive.eval v) -
        (connection a i).primitive.eval v * Dx s := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:R) ≠ 0) hne)
    linear_combination he
  field_simp [hne,hden]
  linear_combination hscaled

end P10_A264947.Type4
