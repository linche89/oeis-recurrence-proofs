import P10_A264947.Type211HermiteTerminal
import P10_A264947.Type211HermiteInitial

namespace P10_A264947.Type211.Admissible
open Grid Hermite

/-- The denominators on the marked-root base of the archived 211 connection.
The square root of the color discriminant is handled on the color torus. -/
def rootDenominators : List Expr :=
  [.var .t,.var .y,Connection.poleProduct,Connection.scale 0,Connection.scale 1,
    Connection.chartCoeff 4,Connection.chartCoeff 10,binit.den,terminalDen] ++
  List.ofFn (fun k : Fin 10 => (reducedForm k.val).den) ++
  List.ofFn (fun k : Fin 9 => (reductionPrimitive k.val).den) ++
  List.ofFn (fun k : Fin 6 => relDen (10+k.val))

def xFree : Expr → Bool
  | .const _ => true
  | .var i => i != .X
  | .add a b | .mul a b => xFree a && xFree b
  | .neg a => xFree a
  | .pow a n => n == 0 || xFree a

theorem xFree_eval {R : Type*} [CommRing R] (e : Expr) (x z t : R) (h : xFree e=true) :
    e.eval (coords x z t) = e.eval (coords 0 z t) := by
  induction e with
  | const => rfl
  | var i => cases i <;> simp_all [xFree,Expr.eval,coords]
  | add a b ha hb =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg₂ (·+·) (ha h₁) (hb h₂)
  | mul a b ha hb =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg₂ (·*·) (ha h₁) (hb h₂)
  | neg a ha => exact congrArg Neg.neg (ha h)
  | pow a n ha =>
    by_cases hn : n=0
    · simp [hn,Expr.eval]
    · exact congrArg (·^n) (ha (by simpa [xFree,hn] using h))

theorem rootDenominators_xFree : ∀ e∈rootDenominators, xFree e=true := by native_decide

/-- Scaling these four numbers by λ with λ⁴=1/660 gives product −3. -/
def sampleRoots : Fin 4 → ℚ := ![2,5,11,-18]
def sampleCoords (i j : Fin 4) : Axis → ℚ :=
  coords 0 (660 / (sampleRoots i)^4) (-(sampleRoots j / sampleRoots i)/3)

/-- Exact rational evaluation at all twelve ordered, distinct pairs of the
reference spectrum. Each test evaluates the expression from the archive. -/
theorem sample_nonzero : ∀ i j : Fin 4, i ≠ j → ∀ e∈rootDenominators,
    e.eval (sampleCoords i j) ≠ (0 : ℚ) := by native_decide

end P10_A264947.Type211.Admissible
