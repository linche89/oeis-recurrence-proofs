import P10_A264947.CompactEulerVerified211

namespace P10_A264947.CompactEuler

theorem compactData211 {A : Type*} [CommRing A] (x : A) :
    ∃ N R, EvaluatedData x 9 138 G211 S211 (Packed.lrow base211) (Packed.lrow target211) N R := by
  obtain ⟨bits,height,h⟩ := trace211
  exact ⟨_,_,Packed.evaluatedData_of_trace bits height 9 138 G211 S211 base211 target211
    (by decide) (by decide) h x⟩

end P10_A264947.CompactEuler
