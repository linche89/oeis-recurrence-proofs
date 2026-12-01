import P10_A264947.Type22TerminalExact
import P10_A264947.Type22HermiteStep0
import P10_A264947.Type22HermiteStep1
import P10_A264947.Type22HermiteStep2
import P10_A264947.Type22HermiteStep3
import P10_A264947.Type22HermiteStep4
import P10_A264947.Type22HermiteStep5
import P10_A264947.MellinRegroup

/-! Full transverse exactness of the archived type-22 ordinary operator
on the regular elliptic chart, including the normalized spectral amplitude. -/
namespace P10_A264947.Type22.Hermite
open Grid Mellin EulerAction Finset
open scoped Type211.Hermite

theorem all_steps (k : Fin 6) : stepChecks k.val=true := by
  fin_cases k
  exacts [step0,step1,step2,step3,step4,step5]

variable {R : Type*} [Field R]

def chartAmplitude (v : Axis → R) (s : R) :=
  ampNum.eval v/ampDen.eval v/s

structure ChartRegular (v : Axis → R) (s : R) : Prop extends Regular v s where
  leading : (coeff 4).eval v≠0
  amplitude : ampDen.eval v≠0
  terminal : terminalDen.eval v≠0
  relation : ∀ j : Fin 6, (relDen (7+j.val)).eval v≠0

variable {K : Type*} [Field K] [CharZero R] [Algebra ℚ K] [Algebra K R]
  [Algebra ℚ R] [IsScalarTower ℚ K R]

private theorem spectral_initial (P : ClosedPeriod K R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0) (reg : ChartRegular v s) :
    Exact P (chartAmplitude v s - (reducedForm 0).value v/s) := by
  have he := amplitude_exact v s (P.dx.restrictScalars ℚ) hx reg.root reg.root_ne reg.leading
  obtain ⟨p,q,hi⟩ := initial_exact P v s hx hz reg.toRegular reg.leading reg.amplitude
  let M := Type211.primitive (v .X) (fun j => (coeff j).eval v)
    (fun j => (coeff (5+j)).eval v/ampDen.eval v)*s
  change chartAmplitude v s = _ + P.dx M at he
  refine ⟨M+p,q,?_⟩
  rw [he,map_add]
  linear_combination hi

theorem ordinary_exact (P : ClosedPeriod K R) (D : Derivation K R R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cz : Function.Commute D P.dy) (reg : ChartRegular v s) :
    Exact P (∑ k : Fin 7, (operatorCoeff k.val).eval v * D^[k.val] (chartAmplitude v s)) := by
  have htend := terminal_exact P v s hx hz reg.toRegular reg.terminal reg.relation
  have he := Type4.hermite_operator_exact P D cx cz (chartAmplitude v s)
    (fun k => (reducedForm k).value v/s) (fun k => (operatorCoeff k).eval v) 6
    (spectral_initial P v s hx hz reg)
    (fun k hk => step_exact P v s D hx hz ht reg.toRegular ⟨k,hk⟩ (all_steps ⟨k,hk⟩))
    (fun k hk => operator_constant v P.dx .X (Or.inl rfl) hx ⟨k,by omega⟩)
    (fun k hk => operator_constant v P.dy .y (Or.inr rfl) hz ⟨k,by omega⟩)
  have hterm : Exact P (∑ k ∈ range (6+1), (operatorCoeff k).eval v *
      ((reducedForm k).value v/s)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact htend
  specialize he hterm
  rw [← Fin.sum_univ_eq_sum_range] at he
  exact he

private theorem operator_length : ordinary22.differential.length=7 := by native_decide

private theorem ordinary_regroup : ordinary22.regroupCheck=true := by native_decide

theorem chart_exactOn (P : ClosedPeriod K R) (D : Derivation K R R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cz : Function.Commute D P.dy) (reg : ChartRegular v s)
    (hθ : ∀ f, P.theta f=(P.t:R)*D f) (hcoord : v .t=(P.t:R)) :
    ordinary22.exactOn P (chartAmplitude v s) := by
  apply ordinary22.exactOn_of_differential ordinary_regroup
  have hdt : dt P = (D : R → R) := by
    funext f
    rw [Mellin.dt,hθ,← mul_assoc,Units.inv_mul,one_mul]
  simp only [show ordinary22.kind=.ordinary from rfl,if_true,hdt,← hcoord]
  have h := ordinary_exact P D v s hx hz ht cx cz reg
  have hc (k : Fin 7) : (operatorCoeff k.val).eval v =
      EulerAction.val (v .t) (ordinary22.differential.getD k.val []) :=
    coefficientPoly_eval v _
  let F (k : ℕ) := EulerAction.val (v .t) (ordinary22.differential.getD k []) *
      D^[k] (chartAmplitude v s)
  have hsum : Exact P (∑ k : Fin 7, F k.val) := by simpa only [F,hc] using h
  change Exact P (∑ k : Fin ordinary22.differential.length, F k.val)
  rwa [Fin.sum_univ_eq_sum_range F,operator_length,← Fin.sum_univ_eq_sum_range F]

private def fallingMoment (j : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | k+1 => Checks.pmul [(j:ℤ)-k,1] (fallingMoment j k)

/-- The order-60 forward recurrence obtained from the original ordinary
telescoper. The archived compressed order-12 recurrence is separate. -/
def momentRows : List (List ℤ) := (List.range 61).map fun j =>
  weightedRow 7 (ordinary22.entry j) (fallingMoment j)

private theorem moment_table : ordinary22.check momentRows=true := by native_decide

theorem chart_moment_recurrence [CharZero K] (P : ClosedPeriod K R) (D : Derivation K R R)
    (v : Axis → R) (s : R) (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cz : Function.Commute D P.dy) (reg : ChartRegular v s)
    (hθ : ∀ f, P.theta f=(P.t:R)*D f) (hcoord : v .t=(P.t:R)) (n : ℕ) :
    ∑ j : Fin 61, (Actual41.evalRow (momentRows.getD j.val []) n : K) *
      moment P (n+j.val) (chartAmplitude v s) = 0 :=
  ordinary22.moment_rec _ moment_table P _ (chart_exactOn P D v s hx hz ht cx cz reg hθ hcoord) n

end P10_A264947.Type22.Hermite
