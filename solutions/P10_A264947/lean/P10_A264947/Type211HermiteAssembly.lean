import P10_A264947.Type211TerminalExact
import P10_A264947.Type211HermiteSteps0
import P10_A264947.Type211HermiteSteps3
import P10_A264947.Type211HermiteSteps6
import P10_A264947.MellinRegroup

/-! Full transverse exactness of the archived type-211 ordinary operator
on the regular elliptic chart, including the normalized spectral amplitude. -/
namespace P10_A264947.Type211.Hermite
open Grid Connection Mellin EulerAction Finset

theorem all_steps (k : Fin 9) : stepChecks k.val=true := by
  by_cases h : k.val<3
  · exact steps0 ⟨k.val,h⟩
  by_cases g : k.val<6
  · have he := steps3 (⟨k.val-3,by omega⟩ : Fin 3)
    rwa [show 3+(k.val-3)=k.val from by omega] at he
  have he := steps6 (⟨k.val-6,by omega⟩ : Fin 3)
  rwa [show 6+(k.val-6)=k.val from by omega] at he

variable {R : Type*} [Field R]

def chartAmplitude (v : Axis → R) (s : R) :=
  normalizedSpectralWeight (v .X) (-3*v .t) (v .y) / s

structure ChartRegular (v : Axis → R) (s : R) : Prop extends Regular v s where
  r : -3*v .t≠0
  z : v .y≠0
  amplitude : amplitudeDen (-3*v .t) (v .y)≠0
  jacobian : chartAt (-3*v .t) (v .y) 12≠0
  discriminant_num : chartAt (-3*v .t) (v .y) 13≠0
  discriminant_den : chartAt (-3*v .t) (v .y) 14≠0
  b1 : chartAt (-3*v .t) (v .y) 17≠0
  br : modeNumerator 18 (v .X) (-3*v .t) (v .y)≠0
  br_den : chartAt (-3*v .t) (v .y) 20≠0
  terminal : terminalDen.eval v≠0
  relation : ∀ j : Fin 6, (relDen (10+j.val)).eval v≠0

variable {K : Type*} [Field K] [CharZero R] [Algebra ℚ K] [Algebra K R]
  [Algebra ℚ R] [IsScalarTower ℚ K R]

private theorem spectral_initial (P : ClosedPeriod K R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0) (reg : ChartRegular v s) :
    Exact P (chartAmplitude v s - (reducedForm 0).value v/s) := by
  have h3 : P.dx (3:R)=0 := by simpa only [Nat.cast_ofNat] using P.dx.map_natCast 3
  have hrx : P.dx (-3*v .t)=0 := by simp [Derivation.leibniz,h3,hx]
  have he := spectral_amplitude_exact (v .X) (-3*v .t) (v .y) s (P.dx.restrictScalars ℚ)
    (by change P.dx (v .X)=1; simp [hx]) hrx (by change P.dx (v .y)=0; simp [hx])
    reg.root reg.root_ne reg.r reg.z reg.amplitude reg.jacobian
    reg.discriminant_num reg.discriminant_den reg.b1 reg.br reg.br_den
  have h4 : discCoeff (-3*v .t) (v .y) 4≠0 := by
    rw [leading]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ reg.z)) (pow_ne_zero _ reg.r)
  obtain ⟨p,q,hi⟩ := initial_exact P v s hx hz reg.toRegular h4 reg.amplitude
  let M := Type211.primitive (v .X) (discCoeff (-3*v .t) (v .y)) (amplitudeCoeff (-3*v .t) (v .y))*s
  change chartAmplitude v s = _ + P.dx M at he
  refine ⟨M+p,q,?_⟩
  rw [he,map_add]
  linear_combination hi

theorem ordinary_exact (P : ClosedPeriod K R) (D : Derivation K R R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cz : Function.Commute D P.dy) (reg : ChartRegular v s) :
    Exact P (∑ k : Fin 10, (operatorCoeff k.val).eval v * D^[k.val] (chartAmplitude v s)) := by
  have htend := terminal_exact P v s hx hz reg.toRegular reg.terminal reg.relation
  have he := Type4.hermite_operator_exact P D cx cz (chartAmplitude v s)
    (fun k => (reducedForm k).value v/s) (fun k => (operatorCoeff k).eval v) 9
    (spectral_initial P v s hx hz reg)
    (fun k hk => step_exact P v s D hx hz ht reg.toRegular ⟨k,hk⟩ (all_steps ⟨k,hk⟩))
    (fun k hk => operator_constant v P.dx .X (Or.inl rfl) hx ⟨k,by omega⟩)
    (fun k hk => operator_constant v P.dy .y (Or.inr rfl) hz ⟨k,by omega⟩)
  have hterm : Exact P (∑ k ∈ range (9+1), (operatorCoeff k).eval v *
      ((reducedForm k).value v/s)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact htend
  specialize he hterm
  rw [← Fin.sum_univ_eq_sum_range] at he
  exact he

private theorem operator_length : operator211.differential.length=10 := by native_decide

theorem chart_exactOn (P : ClosedPeriod K R) (D : Derivation K R R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cz : Function.Commute D P.dy) (reg : ChartRegular v s)
    (hθ : ∀ f, P.theta f=(P.t:R)*D f) (hcoord : v .t=(P.t:R)) :
    operator211.exactOn P (chartAmplitude v s) := by
  apply operator211.exactOn_of_differential regroup211
  have hdt : dt P = (D : R → R) := by
    funext f
    rw [Mellin.dt,hθ,← mul_assoc,Units.inv_mul,one_mul]
  simp only [show operator211.kind=.ordinary from rfl,if_true,hdt,← hcoord]
  have h := ordinary_exact P D v s hx hz ht cx cz reg
  have hc (k : Fin 10) : (operatorCoeff k.val).eval v =
      EulerAction.val (v .t) (operator211.differential.getD k.val []) :=
    coefficientPoly_eval v _
  let F (k : ℕ) := EulerAction.val (v .t) (operator211.differential.getD k []) *
      D^[k] (chartAmplitude v s)
  have hsum : Exact P (∑ k : Fin 10, F k.val) := by simpa only [F,hc] using h
  change Exact P (∑ k : Fin operator211.differential.length, F k.val)
  rwa [Fin.sum_univ_eq_sum_range F,operator_length,← Fin.sum_univ_eq_sum_range F]

theorem chart_moment_recurrence [CharZero K] (P : ClosedPeriod K R) (D : Derivation K R R)
    (v : Axis → R) (s : R) (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cz : Function.Commute D P.dy) (reg : ChartRegular v s)
    (hθ : ∀ f, P.theta f=(P.t:R)*D f) (hcoord : v .t=(P.t:R)) (n : ℕ) :
    ∑ j : Fin 146, (Actual41.evalRow (Checks.rec211.getD j.val []) n : K) *
      moment P (n+j.val) (chartAmplitude v s) = 0 :=
  operator211.moment_rec _ table211 P _ (chart_exactOn P D v s hx hz ht cx cz reg hθ hcoord) n

end P10_A264947.Type211.Hermite
