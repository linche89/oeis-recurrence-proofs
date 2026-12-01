import P10_A264947.SpectralData

namespace P10_A264947.Actual41

private def values := sampleTable 20 6345 compact31

private theorem exact_samples : ∀ n : Fin 6323,
    Ore.remainder 20 (sampleValue compact31 values n) 22 (Ore.integerRows 42 rows n) =
      Vector.replicate 20 0 := by native_decide

/-- Characteristic-zero right reduction by the compact order-20 type-31 operator. -/
theorem actual_compact31_remainder :
    Ore.remainder 20 (Ore.formalKernel 20 compact31) 22 (Ore.formalRows 42 rows) =
      Vector.replicate 20 0 := by
  exact factor_of_cache 20 22 844 249 6345 rows compact31 values rfl
    (by native_decide) (by native_decide) exact_samples

end P10_A264947.Actual41
