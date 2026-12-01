import P10_A264947.Type4ActualPeriod
import P10_A264947.Type211VerifiedPeriod
import P10_A264947.Type31QuadraticPeriod
import P10_A264947.Type22QuadraticPeriod
import P10_A264947.CompactEulerAdaptiveTrace

namespace P10_A264947.Actual41
open CompactEuler

/-- A single finite integer check for the archived type-31 compressed
operator suffices. The five period identities, the contour and the original
array counts are supplied by the formal development. -/
theorem countRecurrence_of_final_check (width : ℕ → ℕ) (height : ℕ)
    (h : Packed.Adaptive.checkTrace width height 16 234 G31 S31 base31 target31=true) :
    CountRecurrence := by
  obtain ⟨r,T,_⟩ := Type211.Admissible.exists_joint_torus ∅ (by simp)
  apply Type4.RationalChart.order41_of_three_on_sheet_torus (fun i => (r i:ℂ))
    (by exact_mod_cast T.product) T.regular T.type4
  · apply Type31.Quadratic.actual_compact_of_data T
    let C := Packed.Adaptive.Input.mk width height 16 G31 S31 base31 target31
    exact ⟨C.numerator,C.remainderPoly,C.evaluated 234 (by change 0<16; decide) (by decide) h _⟩
  · exact Type22.Quadratic.joint_satisfies T
  · exact Type211.Quadratic.actual_compact T

end P10_A264947.Actual41
