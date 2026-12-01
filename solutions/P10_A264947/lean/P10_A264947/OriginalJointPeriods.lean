import P10_A264947.Type4ActualPeriod
import P10_A264947.Type211OriginalPeriod
import P10_A264947.Type31OriginalPeriod
import P10_A264947.Type22QuadraticPeriod

namespace P10_A264947
open TorusComponents Mellin

/-- The four nongeometric equations of the original decomposition hold
for the components of one and the same admissible torus. -/
theorem original_joint_periods : ∃ r : Fin 4 → ℂ, ∏ i, r i=1 ∧
    TorusComponents.IsRegular r ∧
    PositiveRec Checks.rec4 (component r 0) ∧ PositiveRec Checks.rec31 (component r 1) ∧
    PositiveRec Checks.rec22 (component r 2) ∧ PositiveRec Checks.rec211 (component r 3) := by
  obtain ⟨r,T,_⟩ := Type211.Admissible.exists_joint_torus ∅ (by simp)
  have prod : ∏ i, (r i:ℂ)=1 := by exact_mod_cast T.product
  exact ⟨_,prod,T.regular,Type4.RationalChart.actual_type4_recurrence _ prod T.regular T.type4,
    Type31.Quadratic.original_positive T,Type22.Quadratic.joint_positive T,
    Type211.Quadratic.original_positive T⟩

end P10_A264947
