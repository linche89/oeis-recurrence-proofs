import P10_A264947.Type22CompressionCheck
import P10_A264947.Type22HermiteRegular

/-! The archived compressed shift-order-12 relation for the moments of
the normalized type-22 chart, deduced from the six Hermite reductions. -/
namespace P10_A264947.Type22.Hermite
open Grid Mellin EulerAction Finset

/-- The leading coefficient inverted by pseudo-division is a unit on every
sheet above the actual base torus. -/
theorem physical_leading (θ : Phase) {q p : ℂ} (h : Type22Chart.IsBasePair θ q p) :
    IsUnit (val (Type22Chart.Tc p) Ore.leadingRow) := by
  obtain ⟨u,v,hne,hu,hv,rfl,rfl⟩ := h
  have hp : u*v≠0 := by
    have hz {e f x : ℂ} (hr : x^4=e*x^2+2*f*x+3) : x≠0 := by rintro rfl; norm_num at hr
    exact mul_ne_zero (hz hu) (hz hv)
  have hgap := Type22Chart.mellin_parameter_gap _ _ (u*v) hp
    (Type22Chart.product_resolvent (Type22Chart.base_third_ne θ) hne hu hv).2.2 (Type22Chart.base_pairGap θ)
  exact isUnit_iff_ne_zero.mpr (Ore.leading_regular _ (div_ne_zero one_ne_zero (pow_ne_zero _ hp)) hgap)

variable {K R : Type*} [Field K] [Field R] [CharZero R] [Algebra ℚ K]
  [Algebra K R] [Algebra ℚ R] [IsScalarTower ℚ K R]

private theorem theta_commutes (P : ClosedPeriod K R) (D U : Derivation K R R)
    (hθ : ∀ f, P.theta f=(P.t:R)*D f) (hu : U (P.t:R)=0) (dc : Function.Commute D U) :
    Function.Commute P.theta U := by
  intro f
  rw [hθ,hθ,Derivation.leibniz,hu,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,dc f]

/-- The small order-54 Euler operator acts by a transverse exact differential
on the actual normalized type-22 amplitude in any regular chart. -/
theorem compact_exact (P : ClosedPeriod K R) (D : Derivation K R R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hy : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cy : Function.Commute D P.dy) (reg : ChartRegular v s)
    (hθ : ∀ f, P.theta f=(P.t:R)*D f) (hcoord : v .t=(P.t:R))
    (hlc : IsUnit (val (P.t:R) Ore.leadingRow)) :
    operator22.exactOn P (chartAmplitude v s) := by
  have b := Ore.baseTheta_exact_of_ordinary P D hθ v hcoord _
    (ordinary_exact P D v s hx hy ht cx cy reg)
  exact Ore.compressed_exact Ore.pseudo_remainder_checked P _ b
    (theta_commutes P D P.dx hθ P.dx_t cx) (theta_commutes P D P.dy hθ P.dy_t cy) hlc

/-- Every regular type-22 chart period has exactly the frozen thirteen
forward-shift coefficients of Checks.rec22. -/
theorem compact_moment_recurrence [CharZero K] (P : ClosedPeriod K R) (D : Derivation K R R)
    (v : Axis → R) (s : R) (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hy : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0) (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cy : Function.Commute D P.dy) (reg : ChartRegular v s)
    (hθ : ∀ f, P.theta f=(P.t:R)*D f) (hcoord : v .t=(P.t:R))
    (hlc : IsUnit (val (P.t:R) Ore.leadingRow)) (n : ℕ) :
    ∑ j : Fin 13, (Actual41.evalRow (Checks.rec22.getD j.val []) n : K) *
      moment P (n+j.val) (chartAmplitude v s) = 0 :=
  operator22.moment_rec _ table22 P _ (compact_exact P D v s hx hy ht cx cy reg hθ hcoord hlc) n

end P10_A264947.Type22.Hermite
