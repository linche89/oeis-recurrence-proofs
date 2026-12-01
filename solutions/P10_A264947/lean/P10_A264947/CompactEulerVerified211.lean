import P10_A264947.CompactEulerTrace
import P10_A264947.CompactEulerInputs

namespace P10_A264947.CompactEuler

/-- All 137 normalized jet transitions for type 211 and the final zero
remainder are verified against the archived compact recurrence. -/
theorem trace211 : ∃ bits height, Packed.checkTrace bits height 9 138 G211 S211 base211 target211 = true :=
  ⟨9800,12,by native_decide⟩

end P10_A264947.CompactEuler
