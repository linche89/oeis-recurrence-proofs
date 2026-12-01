import P10_A264947.ExclusionCheck

namespace P10_A264947.Exclusion

/-- Nonsingularity of the actual 1406-square archived evaluation matrix. -/
theorem determinant_36_37 : (asMatrix (sampleTable 36 37)).det ≠ 0 :=
  check_det _ (by native_decide)

end P10_A264947.Exclusion
