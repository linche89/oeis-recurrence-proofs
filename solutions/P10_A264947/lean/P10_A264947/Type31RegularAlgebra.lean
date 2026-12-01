import P10_A264947.Type31HermiteAssembly
import P10_A264947.EllipticRegularAlgebra

namespace P10_A264947.Type31.Hermite
open Grid

abbrev Pole := Elliptic.Pole 16 9

/-- The integer discriminant pole is sixteen times the physical color
discriminant. The two connection scales both evaluate to 4t. -/
def poleExpr : Pole → Expr
  | .parameter => .var .t
  | .transverse => .var .y
  | .discriminant => model.delta
  | .connectionPole => model.pole
  | .scale a => model.scale a
  | .leading => coef 1 4
  | .amplitude => ampDen
  | .initial => binit.den
  | .reduced k => (reducedForm k.val).den
  | .primitive k => (primitiveForm k.val).den
  | .terminal => terminalDen
  | .relation j => relDen (17+j.val)

variable {F : Type*} [Field F]

abbrev chartSubalgebra (K : Type*) [Field K] [Algebra K F] (v : Axis → F) (s : F) :=
  Elliptic.chartSubalgebra K poleExpr v s

theorem pole_ne [CharZero F] (v : Axis → F) (s : F) (h : ChartRegular v s) (i : Pole) :
    (poleExpr i).eval v ≠ 0 := by
  cases i with
  | parameter => exact h.t
  | transverse => exact h.r
  | discriminant =>
    rw [poleExpr,disc_spec,← h.root]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ h.root_ne)
  | connectionPole => exact h.G
  | scale a => exact h.W
  | leading => exact h.leading
  | amplitude => exact h.amplitude
  | initial => exact h.initial_den
  | reduced k => exact h.fden k
  | primitive k => exact h.bden k
  | terminal => exact h.terminal
  | relation j => exact h.relation j

end P10_A264947.Type31.Hermite
