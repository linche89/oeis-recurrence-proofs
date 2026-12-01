import P10_A264947.PolynomialGrid

/-! Remove zero derivatives and trivial powers before exact grid evaluation. -/
namespace P10_A264947.Grid.Expr

private def addSmart : Expr → Expr → Expr
  | .const 0, q => q
  | p, .const 0 => p
  | p, q => .add p q

private def mulSmart : Expr → Expr → Expr
  | .const 0, _ | _, .const 0 => .const 0
  | .const 1, q => q
  | p, .const 1 => p
  | p, q => .mul p q

private def powSmart (p : Expr) : ℕ → Expr
  | 0 => .const 1
  | 1 => p
  | k+2 => .pow p (k+2)

def tidy : Expr → Expr
  | .const a => .const a
  | .var a => .var a
  | .add p q => addSmart p.tidy q.tidy
  | .mul p q => mulSmart p.tidy q.tidy
  | .neg p => .neg p.tidy
  | .pow p k => powSmart p.tidy k

@[simp] theorem eval_tidy {R : Type*} [CommRing R] (v : Axis → R) (p : Expr) :
    p.tidy.eval v = p.eval v := by
  induction p with
  | const => rfl
  | var => rfl
  | neg p hp => simp [tidy, eval, hp]
  | add p q hp hq =>
    change (addSmart p.tidy q.tidy).eval v = _
    rw [show eval v (.add p q) = p.eval v + q.eval v by rfl, ← hp, ← hq]
    clear hp hq
    unfold addSmart; split <;> simp_all [eval]
  | mul p q hp hq =>
    change (mulSmart p.tidy q.tidy).eval v = _
    rw [show eval v (.mul p q) = p.eval v * q.eval v by rfl, ← hp, ← hq]
    clear hp hq
    unfold mulSmart; split <;> simp_all [eval]
  | pow p n hp =>
    change (powSmart p.tidy n).eval v = _
    cases n with
    | zero => simp [powSmart, eval]
    | succ n => cases n <;> simp [powSmart, eval, hp]

end P10_A264947.Grid.Expr
