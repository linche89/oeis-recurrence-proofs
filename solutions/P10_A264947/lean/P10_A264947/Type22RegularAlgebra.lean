import P10_A264947.Type22HermiteAssembly
import P10_A264947.EllipticRegularAlgebra

namespace P10_A264947.Type22.Hermite
open Grid

abbrev Pole := Elliptic.Pole 6 6

/-- The connection primitives have the extra transverse denominator y. -/
def poleExpr : Pole → Expr
  | .parameter => .var .t
  | .transverse => .var .y
  | .discriminant => delta
  | .connectionPole => poleProduct
  | .scale a => scale a
  | .leading => coeff 4
  | .amplitude => ampDen
  | .initial => binit.den
  | .reduced k => (reducedForm k.val).den
  | .primitive k => (reductionPrimitive k.val).den
  | .terminal => terminalDen
  | .relation j => relDen (7+j.val)

variable {F : Type*} [Field F]

abbrev chartSubalgebra (K : Type*) [Field K] [Algebra K F] (v : Axis → F) (s : F) :=
  Elliptic.chartSubalgebra K poleExpr v s

theorem pole_ne (v : Axis → F) (s : F) (h : ChartRegular v s) (ht : v .t≠0) (i : Pole) :
    (poleExpr i).eval v≠0 := by
  cases i with
  | parameter => exact ht
  | transverse => exact h.yne
  | discriminant => rw [poleExpr,← h.root]; exact pow_ne_zero _ h.root_ne
  | connectionPole => exact h.G
  | scale a => fin_cases a <;> first | exact h.wz | exact h.wt
  | leading => exact h.leading
  | amplitude => exact h.amplitude
  | initial => exact h.initial_den
  | reduced k => exact h.fden k
  | primitive k => exact h.bden k
  | terminal => exact h.terminal
  | relation j => exact h.relation j

end P10_A264947.Type22.Hermite
