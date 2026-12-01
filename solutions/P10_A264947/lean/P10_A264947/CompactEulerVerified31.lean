import P10_A264947.CompactEulerAdaptiveScan
import P10_A264947.CompactEulerInputs

namespace P10_A264947.CompactEuler

/-- Widen the signed radix every sixteen Euler jets. The checker verifies
the change of representation and both sides of each polynomial identity. -/
def precision31 (n : ℕ) : ℕ := 3000 + 1024*((n+15)/16)

/-- The scan includes 233 normalized jet transitions and sixteen terminal
zero-remainder checks for the archived compact recurrence. -/
theorem trace31 : Packed.Adaptive.checkTrace precision31 13 16 234 G31 S31 base31 target31 = true := by
  native_decide

end P10_A264947.CompactEuler
