import P10_A264947.SpectralData

namespace P10_A264947.Actual41

private def values := sampleTable 12 1221 Checks.rec22

private theorem exact_samples : ∀ n : Fin 1204,
    Ore.remainder 12 (sampleValue Checks.rec22 values n) 17 (Ore.integerRows 29 pairRows n) =
      Vector.replicate 12 0 := by native_decide

/-- Characteristic-zero right reduction by the order-12 type-22 operator. -/
theorem pair_type22_remainder :
    Ore.remainder 12 (Ore.formalKernel 12 Checks.rec22) 17 (Ore.formalRows 29 pairRows) =
      Vector.replicate 12 0 := by
  exact factor_of_cache 12 17 285 54 1221 pairRows Checks.rec22 values rfl
    (by native_decide) (by native_decide) exact_samples

end P10_A264947.Actual41
