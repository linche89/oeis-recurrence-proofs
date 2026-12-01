import P10_A264947.Type4HermiteAssembly
import Mathlib.Tactic.DeriveFintype

/-! A finitely generated algebra for the chart functions and every inverse
used by the initial reduction, the two connections, the terminal row, and
the Ore multiplier. Each coordinate derivative preserves this algebra. -/
namespace P10_A264947.Type4.Hermite
open Grid EulerAction

inductive PoleIndex
  | parameter | amplitude | connectionPole | leading | initial | terminal | compression
  | reduced (i : Fin 7) | primitive (i : Fin 6) | row (a : Fin 2) (i : Fin 3)
  deriving DecidableEq, Fintype

private def compressionPoly : List ℤ → Expr
  | [] => .const 0
  | c::p => .add (.const c) (.mul (.var .t) (compressionPoly p))

private def hPoly : Expr := .mul (.const 2) (.add (.add (.const 1) (.var .y))
  (.mul (.const 3) (.var .t)))

def poleExpr : PoleIndex → Expr
  | .parameter => .var .t
  | .amplitude => hPoly
  | .connectionPole => poleProduct
  | .leading => deltaCoeff 4
  | .initial => initialPrimitive.den
  | .terminal => finalDen
  | .compression => compressionPoly denominator
  | .reduced i => (reduced i.val).den
  | .primitive i => (primitive i.val).den
  | .row a i => (connection a i).denominator

inductive ChartGenerator
  | x | y | t | root | rootInv | poleInv (i : PoleIndex)
  deriving DecidableEq, Fintype

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def generatorValue (v : Axis → F) (s : F) : ChartGenerator → F
  | .x => v .X | .y => v .y | .t => v .t
  | .root => s | .rootInv => s⁻¹ | .poleInv i => ((poleExpr i).eval v)⁻¹

def chartAlgebra (K : Type*) [Field K] [Algebra K F] (v : Axis → F) (s : F) : Subalgebra K F :=
  Algebra.adjoin K (Set.range (generatorValue v s))

theorem generator_mem (v : Axis → F) (s : F) (i : ChartGenerator) :
    generatorValue v s i ∈ chartAlgebra K v s := Algebra.subset_adjoin ⟨i, rfl⟩

theorem coordinate_mem (v : Axis → F) (s : F) (i : Axis) : v i ∈ chartAlgebra K v s := by
  cases i with
  | X => exact generator_mem v s .x
  | y => exact generator_mem v s .y
  | t => exact generator_mem v s .t

theorem expr_mem (v : Axis → F) (s : F) (e : Expr) : e.eval v ∈ chartAlgebra K v s := by
  let S := chartAlgebra K v s
  induction e with
  | const c => exact S.intCast_mem c
  | var i => exact coordinate_mem v s i
  | add _ _ ih ih' => exact S.add_mem ih ih'
  | mul _ _ ih ih' => exact S.mul_mem ih ih'
  | neg _ ih => exact S.neg_mem ih
  | pow _ n ih => exact S.pow_mem ih n

theorem pole_inverse_mem (v : Axis → F) (s : F) (i : PoleIndex) :
    ((poleExpr i).eval v)⁻¹ ∈ chartAlgebra K v s := generator_mem v s (.poleInv i)

theorem amplitude_pole_value (v : Axis → F) :
    (poleExpr .amplitude).eval v = amplitudeDenominator (v .y) (v .t) := by
  simp [poleExpr,hPoly,Expr.eval,amplitudeDenominator]

private theorem compressionPoly_value (v : Axis → F) (cs : List ℤ) :
    (compressionPoly cs).eval v = val (v .t) cs := by
  induction cs with
  | nil => simp [compressionPoly, Expr.eval]
  | cons c cs ih => simp [compressionPoly, Expr.eval, val_cons, ih]

theorem compression_pole_value (v : Axis → F) :
    (poleExpr .compression).eval v = val (v .t) denominator := compressionPoly_value v _

theorem inv_nat_mem (S : Subalgebra K F) (n : ℕ) : ((n:F)⁻¹) ∈ S := by
  simpa using S.algebraMap_mem ((n:K)⁻¹)

variable [CharZero F]

theorem pole_value_ne (v : Axis → F) (h : ChartRegular v) (ht : v .t ≠ 0)
    (hc : val (v .t) denominator ≠ 0) (i : PoleIndex) : (poleExpr i).eval v ≠ 0 := by
  cases i with
  | parameter => exact ht
  | amplitude => rw [amplitude_pole_value]; exact h.amplitude
  | connectionPole => exact h.poles
  | leading => exact leading_coeff_ne v ht
  | initial => exact h.initial
  | terminal => exact h.terminal
  | compression => rwa [compression_pole_value]
  | reduced k => exact h.reducedDen k
  | primitive k => exact h.primitiveDen k
  | row a i =>
    intro hz
    have he := connection_scale v a i
    change (connection a i).denominator.eval v = 0 at hz
    rw [hz, mul_zero] at he
    exact (mul_ne_zero (common_ne v ht a) h.poles) he.symm

variable [Algebra ℚ F]

/-- Coordinate derivatives preserve the finite algebra. The inverse of the
square root appears when differentiating it, and all other inverse-generator
derivatives use only the square of that same inverse. -/
theorem derivative_mem (v : Axis → F) (s : F) (hs : s^2 = delta.eval v) (hne : s ≠ 0)
    (D : Derivation K F F) (Dq : Derivation ℚ F F) (hDq : ∀ b, D b = Dq b)
    (a : Axis) (hv : ∀ i, Dq (v i) = if i=a then 1 else 0)
    {f : F} (hf : f ∈ chartAlgebra K v s) : D f ∈ chartAlgebra K v s := by
  let S := chartAlgebra K v s
  have polynomial (e : Expr) : D (e.eval v) ∈ S := by
    rw [hDq, Expr.deriv_eval Dq v a hv]
    exact expr_mem v s _
  have sqrt_der : (2 : F)*s*D s = D (delta.eval v) := by
    rw [← hs, Derivation.leibniz_pow]
    simp [smul_eq_mul, mul_assoc]
  have rootmem : D s ∈ S := by
    have identity : D s = (2:F)⁻¹*s⁻¹*D (delta.eval v) := by
      rw [← sqrt_der]; field_simp [hne]
    rw [identity]
    exact S.mul_mem (S.mul_mem (inv_nat_mem S 2) (generator_mem v s .rootInv)) (polynomial delta)
  have inv (f : F) (hf : f⁻¹ ∈ S) (hd : D f ∈ S) : D f⁻¹ ∈ S := by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact S.mul_mem (S.neg_mem (S.pow_mem hf 2)) hd
  apply Algebra.adjoin_induction (p := fun f _ => D f ∈ S) _ _ _ _ hf
  · rintro _ ⟨i,rfl⟩
    cases i with
    | x => exact polynomial (.var .X)
    | y => exact polynomial (.var .y)
    | t => exact polynomial (.var .t)
    | root => exact rootmem
    | rootInv => exact inv _ (generator_mem v s .rootInv) rootmem
    | poleInv i => exact inv _ (pole_inverse_mem v s i) (polynomial _)
  · intro c
    simp
  · intro x y _ _ hx hy
    rw [map_add]; exact S.add_mem hx hy
  · intro x y hx hy hdx hdy
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; exact S.add_mem (S.mul_mem hx hdy) (S.mul_mem hy hdx)

end P10_A264947.Type4.Hermite
