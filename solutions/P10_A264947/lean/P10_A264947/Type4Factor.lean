import P10_A264947.SpectralData

namespace P10_A264947.Actual41

private def values := sampleTable 5 1770 Checks.rec4

private theorem exact_samples : ∀ n : Fin 1733,
    Ore.remainder 5 (sampleValue Checks.rec4 values n) 37 (Ore.integerRows 42 rows n) =
      Vector.replicate 5 0 := by native_decide

/-- Characteristic-zero right reduction by the order-5 type-4 operator. -/
theorem actual_type4_remainder :
    Ore.remainder 5 (Ore.formalKernel 5 Checks.rec4) 37 (Ore.formalRows 42 rows) =
      Vector.replicate 5 0 := by
  exact factor_of_cache 5 37 844 24 1770 rows Checks.rec4 values rfl
    (by native_decide) (by native_decide) exact_samples

end P10_A264947.Actual41
