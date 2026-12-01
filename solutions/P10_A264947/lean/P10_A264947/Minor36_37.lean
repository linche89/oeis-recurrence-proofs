import P10_A264947.ExclusionMinorRank
import P10_A264947.Exclusion36_37

namespace P10_A264947
open Checks

/-- Full modular rank, obtained from the independently checked pivot
sequence for this 1406-square sample matrix. -/
theorem minor_36_37 : minorRank 36 37 = (36 + 1) * (37 + 1) :=
  (Exclusion.minorRank_full_iff 36 37).mpr Exclusion.determinant_36_37

end P10_A264947
