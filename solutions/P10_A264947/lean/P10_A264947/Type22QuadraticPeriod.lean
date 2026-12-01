import P10_A264947.Type22QuadraticRestriction
import P10_A264947.Type22PhysicalMoment
import P10_A264947.ScaledPeriod

/-! The actual type-22 component satisfies the compact order-twelve
recurrence on the common admissible torus at every positive index. -/
namespace P10_A264947.Type22.Quadratic
open Mellin TorusComponents
noncomputable section

def orbitModel {r : Fin 4 → ℂ} (T : Physical.Torus r) :
    OrbitModel operator22 (component r 2) := by
  let P := (Physical.closedPeriod T).scaled (1/(16*Type22Chart.turn^3))
  refine {
    Carrier := (Physical.markedChart T).domain.algebra
    ringInst := inferInstance
    algInst := inferInstance
    period := P
    amplitude := Physical.amplitude T
    agrees := ?_
    certificate := ?_ }
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    rw [show P=(Physical.closedPeriod T).scaled (1/(16*Type22Chart.turn^3)) from rfl,moment_scaled]
    exact Physical.component_moment T k
  · exact compact_on_contour T

theorem positive_on_torus {r : Fin 4 → ℂ} (T : Physical.Torus r) :
    PositiveRec Checks.rec22 (component r 2) := (orbitModel T).positive _ table22

theorem base_positive : PositiveRec Checks.rec22 (component baseRadii 2) :=
  positive_on_torus Physical.base

theorem joint_positive {r : Fin 4 → ℝ} (T : Type211.Admissible.JointTorus r) :
    PositiveRec Checks.rec22 (component (fun i => (r i:ℂ)) 2) := positive_on_torus (torusOfJoint T)

theorem joint_satisfies {r : Fin 4 → ℝ} (T : Type211.Admissible.JointTorus r) :
    Actual41.SatisfiesComplex Checks.rec22 (component (fun i => (r i:ℂ)) 2) :=
  fun n hn => joint_positive T n (by omega)

end
end P10_A264947.Type22.Quadratic
