import P10_A264947.CompactEulerVerified31
import P10_A264947.CompactEulerAdaptiveTrace

namespace P10_A264947.CompactEuler

theorem compactData31 {A : Type*} [CommRing A] (x : A) :
    ∃ N R, EvaluatedData x 16 234 G31 S31 (Packed.lrow base31) (Packed.lrow target31) N R := by
  let C := Packed.Adaptive.Input.mk precision31 13 16 G31 S31 base31 target31
  exact ⟨C.numerator,C.remainderPoly,C.evaluated 234 (by decide) (by decide) trace31 x⟩

end P10_A264947.CompactEuler
