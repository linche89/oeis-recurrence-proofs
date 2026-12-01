import P10_A264947.Type31HermiteExact
import P10_A264947.Type31HermiteTerminal

namespace P10_A264947.Type31.Hermite
open Grid Type211.Hermite Mellin EulerAction Finset

variable {K R : Type*} [Field K] [Field R] [CharZero R]
  [Algebra ℚ K] [Algebra K R] [Algebra ℚ R] [IsScalarTower ℚ K R]

private def scalarChecks (p : Expr) : Prop := (p.differentiate .X).tidy.normZero=true ∧
    (p.differentiate .y).tidy.normZero=true
private instance (p : Expr) : Decidable (scalarChecks p) := by unfold scalarChecks; infer_instance

private theorem scalars : (∀ k : Fin 17, scalarChecks (operatorCoeff k.val)) ∧
    (∀ j : Fin 9, scalarChecks (relNum (17+j.val)) ∧ scalarChecks (relDen (17+j.val))) := by
  native_decide

omit [CharZero R] in
private theorem scalar_constant (v : Axis → R) (D : Derivation K R R) (a : Axis)
    (ha : a = .X ∨ a = .y) (hv : ∀ j, D (v j)=if j=a then 1 else 0)
    (e : Expr) (he : scalarChecks e) : D (e.eval v)=0 := by
  have h : (e.differentiate a).tidy.normZero=true := by
    rcases ha with rfl|rfl
    · exact he.1
    · exact he.2
  exact ((Expr.deriv_eval (D.restrictScalars ℚ) v a hv e).trans
    (by simpa only [Expr.eval_tidy] using Expr.normZero_sound _ h v))

omit [CharZero R] in
theorem operator_constant (v : Axis → R) (D : Derivation K R R) (a : Axis)
    (ha : a = .X ∨ a = .y) (hv : ∀ j, D (v j)=if j=a then 1 else 0)
    (k : Fin 17) : D ((operatorCoeff k.val).eval v)=0 :=
  scalar_constant v D a ha hv _ (scalars.1 k)

def terminalX (v : Axis → R) (s : R) (j : Fin 9) :=
  -((v .y)^basisPower j * ((model.primitive 0 (basisIndex j)).eval v/(model.den 0).eval v/s))
def terminalY (v : Axis → R) (s : R) (j : Fin 9) := (v .y)^basisPower j * (v .X^(basisIndex j).val/s)
def terminalScalar (v : Axis → R) (j : Fin 9) :=
  (operatorCoeff 16).eval v*(relNum (17+j.val)).eval v/(relDen (17+j.val)).eval v

theorem basis_explicit (P : ClosedPeriod K R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0) (reg : Regular v s) (j : Fin 9) :
    (terminalBasis j).eval v / (model.den 0).eval v / s = P.dx (terminalX v s j)+P.dy (terminalY v s j) := by
  let i := basisIndex j
  let p := Type31.r^basisPower j
  let w := p.eval v
  let N := (model.numerator 0 i).eval v
  let M := (model.primitive 0 i).eval v
  let den := (model.den 0).eval v
  have hden : den≠0 := mul_ne_zero reg.W reg.G
  have hw : P.dx w=0 := by
    change P.dx ((v .y) ^ basisPower j)=0
    simp [Derivation.leibniz_pow,hx]
  have hp : (p.differentiate .y).eval v = P.dy w :=
    (Expr.deriv_eval (P.dy.restrictScalars ℚ) v .y hz p).symm
  have hc := elliptic_connection 0 i v (P.dx.restrictScalars ℚ) (P.dy.restrictScalars ℚ)
    hx hz s reg.root reg.root_ne hden
  change P.dy (v .X^i.val/s) = N/den/s + P.dx (M/den/s) at hc
  have hrow : (terminalBasis j).eval v = P.dy w * v .X^i.val*den + w*N := by
    change (p.differentiate .y).eval v*v .X^i.val*den+w*N=_
    rw [hp]
  change _ = P.dx (-(w*(M/den/s))) + P.dy (w*(v .X^i.val/s))
  rw [hrow,map_neg,Derivation.leibniz,Derivation.leibniz,hc,hw]
  simp only [smul_eq_mul,mul_zero,add_zero]
  change _ / den / s = _
  field_simp [hden,reg.root_ne]
  ring

theorem terminal_explicit (P : ClosedPeriod K R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0) (reg : Regular v s)
    (hL : terminalDen.eval v≠0) (hr : ∀ j : Fin 9, (relDen (17+j.val)).eval v≠0) :
    (∑ k : Fin 17, (operatorCoeff k.val).eval v*(model.value (reducedForm k.val) v/s)) =
      P.dx (-(∑ j, terminalScalar v j*terminalX v s j)) +
      P.dy (-(∑ j, terminalScalar v j*terminalY v s j)) := by
  let W (j : Fin 9) := (operatorCoeff 16).eval v*(relNum (17+j.val)).eval v/(relDen (17+j.val)).eval v
  have wt (D : Derivation K R R) (a : Axis) (ha : a = .X ∨ a = .y)
      (hv : ∀ j, D (v j)=if j=a then 1 else 0) (j : Fin 9) : D (W j)=0 := by
    have ho := operator_constant v D a ha hv 16
    change D ((operatorCoeff 16).eval v)=0 at ho
    have hn := scalar_constant v D a ha hv _ (scalars.2 j).1
    have hd := scalar_constant v D a ha hv _ (scalars.2 j).2
    change D ((operatorCoeff 16).eval v * _ / _) = 0
    simp [Derivation.leibniz_div,Derivation.leibniz,ho,hn,hd]
  have hUV (j : Fin 9) : W j*((terminalBasis j).eval v/(model.den 0).eval v/s) =
      P.dx (W j*terminalX v s j)+P.dy (W j*terminalY v s j) := by
    rw [basis_explicit P v s hx hz reg j,Derivation.leibniz,Derivation.leibniz,
      wt P.dx .X (Or.inl rfl) hx j,wt P.dy .y (Or.inr rfl) hz j]
    simp [smul_eq_mul,mul_add]
  change _ = P.dx (-(∑ j : Fin 9, W j*terminalX v s j)) + P.dy (-(∑ j : Fin 9, W j*terminalY v s j))
  have e := congrArg (fun q : R => q/s) (terminal_identity v hL reg.G reg.W reg.fden hr)
  change ((∑ k : Fin 17, _*_) + (∑ j : Fin 9, W j*_))/s = 0/s at e
  simp only [zero_div,add_div,Finset.sum_div,mul_div_assoc,hUV,sum_add_distrib] at e
  rw [map_neg,map_sum,map_neg,map_sum]
  linear_combination e

theorem terminal_exact (P : ClosedPeriod K R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0) (reg : Regular v s)
    (hL : terminalDen.eval v≠0) (hr : ∀ j : Fin 9, (relDen (17+j.val)).eval v≠0) :
    Exact P (∑ k : Fin 17, (operatorCoeff k.val).eval v*(model.value (reducedForm k.val) v/s)) :=
  ⟨_,_,terminal_explicit P v s hx hz reg hL hr⟩

end P10_A264947.Type31.Hermite
