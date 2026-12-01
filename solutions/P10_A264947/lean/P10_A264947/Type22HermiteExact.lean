import P10_A264947.Type22HermiteRows
import P10_A264947.Type22HermiteDerivative
import P10_A264947.Type22Amplitude
import P10_A264947.Type4HermiteCalculus

namespace P10_A264947.Type22.Hermite
open Grid Mellin EulerAction
open Type211 (reduced)
open scoped Type211.Hermite

private def supported (f : Form) : Prop :=
  (∀ i, (f.coeffs i).bound .X=0) ∧ f.den.bound .X=0 ∧
  (f.den.differentiate .y).tidy.normZero=true

private instance (f : Form) : Decidable (supported f) := by unfold supported; infer_instance

private theorem supports : supported binit ∧ poleProduct.bound .X = 0 ∧
    (∀ k : Fin 7, supported (reducedForm k.val)) ∧
    (∀ k : Fin 6, supported (reductionPrimitive k.val)) := by native_decide

variable {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]

/-- Every displayed regularity condition concerns a divisor of one of the
original elliptic, Hermite or terminal rational forms. -/
structure Regular (v : Axis → R) (s : R) : Prop where
  root : s^2=delta.eval v
  root_ne : s≠0
  yne : v .y≠0
  G : poleProduct.eval v≠0
  wz : (scale 0).eval v≠0
  wt : (scale 1).eval v≠0
  initial_den : binit.den.eval v≠0
  fden : ∀ k : Fin 7, (reducedForm k.val).den.eval v≠0
  bden : ∀ k : Fin 6, (reductionPrimitive k.val).den.eval v≠0

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra K R] [IsScalarTower ℚ K R]

private theorem zDerivative (P : ClosedPeriod K R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j) = if j = Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j) = if j = Axis.y then 1 else 0) (reg : Regular v s)
    (f : Form) (hs : supported f) (hd : f.den.eval v≠0) :
    P.dy (f.value v/s) = zCovariant v f/s + P.dx (exactPrimitive 0 f v s) := by
  have hzd := Expr.normZero_sound _ hs.2.2 v
  rw [Expr.eval_tidy, ← Expr.deriv_eval (P.dy.restrictScalars ℚ) v .y hz] at hzd
  exact zCovariant_derivative f v (P.dx.restrictScalars ℚ) (P.dy.restrictScalars ℚ) hx hz s reg.root reg.root_ne reg.yne reg.wz reg.G hd
    (fun i => Type4.x_constant v (P.dx.restrictScalars ℚ) hx _ (hs.1 i)) (Type4.x_constant v (P.dx.restrictScalars ℚ) hx _ hs.2.1)
    (Type4.x_constant v (P.dx.restrictScalars ℚ) hx _ supports.2.1) hzd

theorem initial_explicit (P : ClosedPeriod K R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j) = if j = Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j) = if j = Axis.y then 1 else 0) (reg : Regular v s)
    (h4 : (coeff 4).eval v≠0) (hH : ampDen.eval v≠0) :
    (reduced (v .X) (fun j => (coeff j).eval v) (fun j => (coeff (5+j)).eval v/ampDen.eval v)/s -
      (reducedForm 0).value v/s) =
      P.dx (-exactPrimitive 0 binit v s) + P.dy (binit.value v/s) := by
  have e := initial_reduction v (reg.fden 0) reg.initial_den reg.wz reg.G h4 hH
  have d := zDerivative P v s hx hz reg binit supports.1 reg.initial_den
  change _ = P.dx (-exactPrimitive 0 binit v s)+P.dy (binit.value v/s)
  rw [e,d,map_neg,add_div]
  change _ - fzero.value v / s = _
  ring

theorem initial_exact (P : ClosedPeriod K R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j) = if j = Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j) = if j = Axis.y then 1 else 0) (reg : Regular v s)
    (h4 : (coeff 4).eval v≠0) (hH : ampDen.eval v≠0) :
    Exact P (reduced (v .X) (fun j => (coeff j).eval v) (fun j => (coeff (5+j)).eval v/ampDen.eval v)/s -
      (reducedForm 0).value v/s) :=
  ⟨_,_,initial_explicit P v s hx hz reg h4 hH⟩

theorem step_explicit (P : ClosedPeriod K R) (v : Axis → R) (s : R) (Dt : Derivation K R R)
    (hx : ∀ j, P.dx (v j) = if j = Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j) = if j = Axis.y then 1 else 0)
    (ht : ∀ j, Dt (v j) = if j = Axis.t then 1 else 0) (reg : Regular v s)
    (k : Fin 6) (hstep : stepChecks k.val=true) :
    (Dt ((reducedForm k.val).value v/s) - (reducedForm (k.val+1)).value v/s) =
      P.dx (exactPrimitive 1 (reducedForm k.val) v s - exactPrimitive 0 (reductionPrimitive k.val) v s) +
      P.dy ((reductionPrimitive k.val).value v/s) := by
  let f := reducedForm k.val
  let b := reductionPrimitive k.val
  have hf : supported f := supports.2.2.1 ⟨k.val,by omega⟩
  have d := tCovariant_derivative f v (P.dx.restrictScalars ℚ) (Dt.restrictScalars ℚ) hx ht s reg.root reg.root_ne reg.yne reg.wt reg.G
    (reg.fden ⟨k.val,by omega⟩) (fun i => Type4.x_constant v (P.dx.restrictScalars ℚ) hx _ (hf.1 i))
    (Type4.x_constant v (P.dx.restrictScalars ℚ) hx _ hf.2.1) (Type4.x_constant v (P.dx.restrictScalars ℚ) hx _ supports.2.1)
  have z := zDerivative P v s hx hz reg b (supports.2.2.2 k) (reg.bden k)
  change Dt (f.value v/s) = tCovariant v f/s + P.dx (exactPrimitive 1 f v s) at d
  have he := step_of_checks v k.val hstep reg.wz reg.wt reg.G (reg.fden ⟨k.val,by omega⟩)
    (reg.fden ⟨k.val+1,by omega⟩) (reg.bden k)
  change _ = P.dx (exactPrimitive 1 f v s-exactPrimitive 0 b v s)+P.dy (b.value v/s)
  change Dt (f.value v/s) - _ = _
  rw [d,z,map_sub]
  change tCovariant v (reducedForm k.val) / s + _ - _ = _
  rw [he,add_div]
  dsimp only [b]
  ring

theorem step_exact (P : ClosedPeriod K R) (v : Axis → R) (s : R) (Dt : Derivation K R R)
    (hx : ∀ j, P.dx (v j) = if j = Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j) = if j = Axis.y then 1 else 0)
    (ht : ∀ j, Dt (v j) = if j = Axis.t then 1 else 0) (reg : Regular v s)
    (k : Fin 6) (hstep : stepChecks k.val=true) :
    Exact P (Dt ((reducedForm k.val).value v/s) - (reducedForm (k.val+1)).value v/s) :=
  ⟨_,_,step_explicit P v s Dt hx hz ht reg k hstep⟩

end P10_A264947.Type22.Hermite
