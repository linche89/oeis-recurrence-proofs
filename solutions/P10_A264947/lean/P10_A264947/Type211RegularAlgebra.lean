import P10_A264947.Type211HermiteAssembly
import P10_A264947.EllipticRegularAlgebra

namespace P10_A264947.Type211.Hermite
open Grid Connection

abbrev Pole := Elliptic.Pole 9 6

/-- The finite list of chart and scalar poles. The discriminant here is
the archived Dtilde, with s²=Dtilde and r=-3t. -/
def poleExpr : Pole → Expr
  | .parameter => .var .t
  | .transverse => .var .y
  | .discriminant => Connection.delta
  | .connectionPole => poleProduct
  | .scale a => scale a
  | .leading => chartCoeff 4
  | .amplitude => chartCoeff 10
  | .initial => binit.den
  | .reduced k => (reducedForm k.val).den
  | .primitive k => (reductionPrimitive k.val).den
  | .terminal => terminalDen
  | .relation j => relDen (10+j.val)

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

abbrev chartSubalgebra (K : Type*) [Field K] [Algebra K F] (v : Axis → F) (s : F) :=
  Elliptic.chartSubalgebra K poleExpr v s

theorem pole_ne [CharZero F] (v : Axis → F) (s : F) (h : ChartRegular v s) (i : Pole) :
    (poleExpr i).eval v ≠ 0 := by
  cases i with
  | parameter =>
    change v .t≠0
    intro hz
    exact h.r (by rw [hz,mul_zero])
  | transverse => exact h.z
  | discriminant =>
    rw [poleExpr,delta_eval,← h.root]
    exact pow_ne_zero _ h.root_ne
  | connectionPole => exact h.G
  | scale a =>
    fin_cases a
    · exact h.wz
    · exact h.wt
  | leading =>
    rw [poleExpr,chartCoeff_eval]
    change discCoeff (-3*v .t) (v .y) 4≠0
    rw [leading]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h.z)) (pow_ne_zero _ h.r)
  | amplitude =>
    rw [poleExpr,chartCoeff_eval]
    exact h.amplitude
  | initial => exact h.initial_den
  | reduced k => exact h.fden k
  | primitive k => exact h.bden k
  | terminal => exact h.terminal
  | relation j => exact h.relation j

end P10_A264947.Type211.Hermite
