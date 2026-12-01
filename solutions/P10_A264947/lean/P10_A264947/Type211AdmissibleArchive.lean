import P10_A264947.Type211AdmissibleSample
import P10_A264947.Type31HermiteTerminal
import P10_A264947.CompactEulerInputs
import P10_A264947.EulerAction

namespace P10_A264947.Type211.Admissible
open Grid

def scalarExpr (row : List ℤ) : Expr :=
  row.foldr (fun a b => .add (.const a) (.mul (.var .t) b)) (.const 0)

theorem scalarExpr_eval {R : Type*} [CommRing R] (v : Axis → R) (row : List ℤ) :
    (scalarExpr row).eval v = EulerAction.val (v .t) row := by
  induction row with
  | nil => simp [scalarExpr,Expr.eval,EulerAction.val]
  | cons a l ih => change (a:R)+v .t*(scalarExpr l).eval v = _; rw [ih]; rfl

def archive211 : List Expr := rootDenominators ++ [scalarExpr CompactEuler.G211,scalarExpr CompactEuler.S211]

def archive31 : List Expr :=
  [.var .y,.var .t,Type31.model.pole,Type31.model.scale 0,Type31.model.scale 1,
   Type31.ampDen,Type31.coef 1 4,Type31.b1Den,Type31.brDen,Type31.jacNum,
   Type31.Hermite.binit.den,Type31.Hermite.terminalDen,scalarExpr CompactEuler.G31,
   scalarExpr CompactEuler.S31] ++
  List.ofFn (fun k : Fin 17 => (Type31.Hermite.reducedForm k.val).den) ++
  List.ofFn (fun k : Fin 16 => (Type31.Hermite.primitiveForm k.val).den) ++
  List.ofFn (fun k : Fin 9 => Type31.Hermite.relDen (17+k.val))

def sampleCoords31 (i j : Fin 4) : Axis → ℚ :=
  coords 0 (sampleRoots j/sampleRoots i) (660/(sampleRoots i^3*sampleRoots j))

theorem compact211_checks : ∀ i j : Fin 4, i≠j → ∀ e ∈
    [scalarExpr CompactEuler.G211,scalarExpr CompactEuler.S211], xFree e=true ∧
    e.eval (sampleCoords i j) ≠ (0:ℚ) := by native_decide

theorem archive31_checks : (∀ e ∈ archive31, xFree e=true) ∧
    ∀ i j : Fin 4, i≠j → ∀ e ∈ archive31, e.eval (sampleCoords31 i j) ≠ (0:ℚ) := by native_decide

theorem archive211_checks : (∀ e ∈ archive211, xFree e=true) ∧
    ∀ i j : Fin 4, i≠j → ∀ e ∈ archive211, e.eval (sampleCoords i j) ≠ (0:ℚ) := by
  constructor
  · intro e he
    rcases List.mem_append.mp he with h|h
    · exact rootDenominators_xFree e h
    · exact (compact211_checks 0 1 (by decide) e h).1
  · intro i j h e he
    rcases List.mem_append.mp he with q|q
    · exact sample_nonzero i j h e q
    · exact (compact211_checks i j h e q).2

end P10_A264947.Type211.Admissible
