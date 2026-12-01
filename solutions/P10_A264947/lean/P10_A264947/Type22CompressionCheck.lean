import P10_A264947.Type22PseudoCompression

/-! A single exact integer evaluation checks all six polynomial remainders
of the real compressed operator, using the proved coefficient bound. -/
namespace P10_A264947.Type22.Ore

theorem pseudo_remainder_checked : check=true := by native_decide

end P10_A264947.Type22.Ore
