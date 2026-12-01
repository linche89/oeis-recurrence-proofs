import P10_A264947.PolynomialGrid
import Init.Grind.Ring.CommSolver
import Mathlib.Algebra.Ring.GrindInstances

/-! # Exact polynomial zero checks for the type-4 chart

Encode the three coordinates as variables 0, 1, 2 in Lean's commutative ring
normalizer. Its integer-coefficient normal form is independent of the target
ring, so one Boolean check proves the identity at every specialization.
-/

namespace P10_A264947.Grid.Expr

private def encode : Expr → Lean.Grind.CommRing.Expr
  | .const z => .intCast z
  | .var .X => .var 0
  | .var .y => .var 1
  | .var .t => .var 2
  | .add p q => .add (encode p) (encode q)
  | .mul p q => .mul (encode p) (encode q)
  | .neg p => .neg (encode p)
  | .pow p n => .pow (encode p) n

private def ringContext {R : Type*} (v : Axis → R) : Lean.Grind.CommRing.Context R :=
  .branch 1 (.leaf (v .X)) (.branch 2 (.leaf (v .y)) (.leaf (v .t)))

private theorem encode_eval {R : Type*} [CommRing R] (v : Axis → R) (e : Expr) :
    (encode e).denote (ringContext v) = e.eval v := by
  induction e with
  | const z => rfl
  | var a => cases a <;> rfl
  | add p q hp hq => exact congrArg₂ (· + ·) hp hq
  | mul p q hp hq => exact congrArg₂ (· * ·) hp hq
  | neg p hp => exact congrArg Neg.neg hp
  | pow p n hp => exact congrArg (fun x : R => x^n) hp

/-- Sparse integer polynomial in X, y, t, in the solver's monomial order. -/
def normalize (e : Expr) : Lean.Grind.CommRing.Poly := (encode e).toPoly

/-- Decide whether the integer normal form vanishes. -/
def normZero (e : Expr) : Bool := e.normalize == .num 0

theorem normZero_sound {R : Type*} [CommRing R] (e : Expr) (h : e.normZero = true)
    (v : Axis → R) : e.eval v = 0 := by
  calc
    e.eval v = (encode e).denote (ringContext v) := (encode_eval v e).symm
    _ = (Lean.Grind.CommRing.Expr.intCast 0).denote (ringContext v) :=
      Lean.Grind.CommRing.Expr.eq_of_toPoly_eq (ringContext v) (encode e) (.intCast 0) h
    _ = 0 := (Int.cast_zero : ((0 : ℤ) : R) = 0)

/-- Specialization to the rectangular checks used by `Type4.GridZero`. -/
theorem normZero_grid (e : Expr) (h : e.normZero = true) :
    ∀ i : Fin (e.bound .X + 1), ∀ j : Fin (e.bound .y + 1), ∀ k : Fin (e.bound .t + 1),
      e.eval (coords (i.val : ℤ) j.val k.val) = 0 :=
  fun i j k => e.normZero_sound h (coords (i.val : ℤ) j.val k.val)

end P10_A264947.Grid.Expr
