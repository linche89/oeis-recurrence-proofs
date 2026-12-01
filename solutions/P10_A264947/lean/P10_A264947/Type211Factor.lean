import P10_A264947.SpectralData

namespace P10_A264947.Actual41

private def values := sampleTable 20 1609 compact211

private theorem exact_samples : ∀ n : Fin 1600,
    Ore.remainder 20 (sampleValue compact211 values n) 9 (Ore.integerRows 29 pairRows n) =
      Vector.replicate 20 0 := by native_decide

/-- Characteristic-zero right reduction by the compact order-20 type-211 operator. -/
theorem pair_compact211_remainder :
    Ore.remainder 20 (Ore.formalKernel 20 compact211) 9 (Ore.formalRows 29 pairRows) =
      Vector.replicate 20 0 := by
  exact factor_of_cache 20 9 285 146 1609 pairRows compact211 values rfl
    (by native_decide) (by native_decide) exact_samples

end P10_A264947.Actual41
