import P10_A264947.ExclusionMinorRank
import P10_A264947.Exclusion37_36

namespace P10_A264947
open Checks

/-- Full modular rank, obtained from the independently checked pivot
sequence for this 1406-square sample matrix. -/
theorem minor_37_36 : minorRank 37 36 = (37 + 1) * (36 + 1) :=
  (Exclusion.minorRank_full_iff 37 36).mpr Exclusion.determinant_37_36

end P10_A264947
