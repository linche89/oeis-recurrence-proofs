import P10_A264947.Type31TerminalExact
import P10_A264947.Type31Weights
import P10_A264947.Type31HermiteSteps0
import P10_A264947.Type31HermiteSteps2
import P10_A264947.Type31HermiteSteps4
import P10_A264947.Type31HermiteSteps6
import P10_A264947.Type31HermiteSteps8
import P10_A264947.Type31HermiteSteps10
import P10_A264947.Type31HermiteSteps12
import P10_A264947.Type31HermiteSteps14
import P10_A264947.MellinRegroup

/-! The full type-31 ordinary differential certificate on the regular elliptic chart. -/
namespace P10_A264947.Type31.Hermite
open Grid Mellin EulerAction Finset

theorem all_steps (k : Fin 16) : stepChecks k.val=true := by
  fin_cases k
  · exact steps0 0
  · exact steps0 1
  · exact steps2 0
  · exact steps2 1
  · exact steps4 0
  · exact steps4 1
  · exact steps6 0
  · exact steps6 1
  · exact steps8 0
  · exact steps8 1
  · exact steps10 0
  · exact steps10 1
  · exact steps12 0
  · exact steps12 1
  · exact steps14 0
  · exact steps14 1

variable {R : Type*} [Field R]

def chartAmplitude (v : Axis → R) (s : R) := spectralWeight v/s

structure ChartRegular (v : Axis → R) (s : R) : Prop extends Regular v s where
  r : v .y≠0
  t : v .t≠0
  amplitude : ampDen.eval v≠0
  leading : (coef 1 4).eval v≠0
  terminal : terminalDen.eval v≠0
  relation : ∀ j : Fin 9, (relDen (17+j.val)).eval v≠0

variable {K : Type*} [Field K] [CharZero R] [Algebra ℚ K] [Algebra K R]
  [Algebra ℚ R] [IsScalarTower ℚ K R]

theorem ordinary_exact (P : ClosedPeriod K R) (D : Derivation K R R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cz : Function.Commute D P.dy) (reg : ChartRegular v s) :
    Exact P (∑ k : Fin 17, (operatorCoeff k.val).eval v * D^[k.val] (chartAmplitude v s)) := by
  have htend := terminal_exact P v s hx hz reg.toRegular reg.terminal reg.relation
  have he := Type4.hermite_operator_exact P D cx cz (chartAmplitude v s)
    (fun k => model.value (reducedForm k) v/s) (fun k => (operatorCoeff k).eval v) 16
    (initial_exact P v s hx hz reg.toRegular reg.leading reg.amplitude reg.r reg.t)
    (fun k hk => step_exact P D v s hx hz ht reg.toRegular ⟨k,hk⟩ (all_steps ⟨k,hk⟩))
    (fun k hk => operator_constant v P.dx .X (Or.inl rfl) hx ⟨k,by omega⟩)
    (fun k hk => operator_constant v P.dy .y (Or.inr rfl) hz ⟨k,by omega⟩)
  have hterm : Exact P (∑ k ∈ range (16+1), (operatorCoeff k).eval v *
      (model.value (reducedForm k) v/s)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact htend
  specialize he hterm
  rw [← Fin.sum_univ_eq_sum_range] at he
  exact he

private theorem operator_length : operator31.differential.length=17 := by native_decide

theorem chart_exactOn (P : ClosedPeriod K R) (D : Derivation K R R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cz : Function.Commute D P.dy) (reg : ChartRegular v s)
    (hθ : ∀ f, P.theta f=(P.t:R)*D f) (hcoord : v .t=(P.t:R)) :
    operator31.exactOn P (chartAmplitude v s) := by
  apply operator31.exactOn_of_differential regroup31
  have hdt : dt P = (D : R → R) := by
    funext f
    rw [Mellin.dt,hθ,← mul_assoc,Units.inv_mul,one_mul]
  simp only [show operator31.kind=.ordinary from rfl,if_true,hdt,← hcoord]
  have h := ordinary_exact P D v s hx hz ht cx cz reg
  have hc (k : Fin 17) : (operatorCoeff k.val).eval v =
      EulerAction.val (v .t) (operator31.differential.getD k.val []) :=
    coefficientPoly_eval v _
  let F (k : ℕ) := EulerAction.val (v .t) (operator31.differential.getD k []) *
      D^[k] (chartAmplitude v s)
  have hsum : Exact P (∑ k : Fin 17, F k.val) := by simpa only [F,hc] using h
  change Exact P (∑ k : Fin operator31.differential.length, F k.val)
  rwa [Fin.sum_univ_eq_sum_range F,operator_length,← Fin.sum_univ_eq_sum_range F]

theorem chart_moment_recurrence [CharZero K] (P : ClosedPeriod K R) (D : Derivation K R R)
    (v : Axis → R) (s : R) (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cz : Function.Commute D P.dy) (reg : ChartRegular v s)
    (hθ : ∀ f, P.theta f=(P.t:R)*D f) (hcoord : v .t=(P.t:R)) (n : ℕ) :
    ∑ j : Fin 254, (Actual41.evalRow (Checks.rec31.getD j.val []) n : K) *
      moment P (n+j.val) (chartAmplitude v s) = 0 :=
  operator31.moment_rec _ table31 P _ (chart_exactOn P D v s hx hz ht cx cz reg hθ hcoord) n

end P10_A264947.Type31.Hermite
