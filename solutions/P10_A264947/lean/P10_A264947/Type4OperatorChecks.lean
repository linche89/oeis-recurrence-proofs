import P10_A264947.Checks

namespace P10_A264947
open Checks

/-- The compressed Euler operator is the archived Ore left multiple. -/
theorem ore4_identity : ore4_check = true := by native_decide

/-- The order-five shift recurrence is the normalized Mellin transform. -/
theorem mellin4_conversion : mellin4_check = true := by native_decide

end P10_A264947
