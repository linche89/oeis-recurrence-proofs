import P10_A264947.Type211QuadraticPeriod
import P10_A264947.CompactEulerVerified211

namespace P10_A264947.Type211.Quadratic

/-- The archived compact order-twenty recurrence for the genuine
type-211 component on the shared admissible contour. -/
theorem actual_compact {r : Fin 4 → ℝ} (T : Admissible.JointTorus r) :
    Actual41.SatisfiesComplex Actual41.compact211
      (TorusComponents.component (fun i => (r i:ℂ)) 3) :=
  actual_compact_of_trace T CompactEuler.trace211

end P10_A264947.Type211.Quadratic
