import P10_A264947.Type31QuadraticPeriod
import P10_A264947.CompactEulerData31

namespace P10_A264947.Type31.Quadratic

theorem actual_compact {r : Fin 4 → ℝ} (T : Type211.Admissible.JointTorus r) :
    Actual41.SatisfiesComplex Actual41.compact31 (TorusComponents.component (fun i => (r i:ℂ)) 1) :=
  actual_compact_of_data T (CompactEuler.compactData31 _)

end P10_A264947.Type31.Quadratic
