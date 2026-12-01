import P10_A264947.CompactEulerInputs
import P10_A264947.OrdinaryEulerBridge

namespace P10_A264947.CompactEuler

/-- The ordinary operator is multiplied by t³ for type 211 and by t⁶
for type 31 when expressed in the Euler basis. -/
theorem ordinaryColumns211 :
    OrdinaryEulerBridge.columnCheck 9 3 base211 Mellin.operator211.differential = true := by native_decide

theorem ordinaryColumns31 :
    OrdinaryEulerBridge.columnCheck 16 6 base31 Mellin.operator31.differential = true := by native_decide

end P10_A264947.CompactEuler
