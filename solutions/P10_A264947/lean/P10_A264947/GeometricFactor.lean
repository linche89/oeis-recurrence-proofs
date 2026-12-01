import P10_A264947.SpectralData

namespace P10_A264947.Actual41

private def values := sampleTable 1 886 Checks.rec1111

private theorem exact_samples : ∀ n : Fin 845,
    Ore.remainder 1 (sampleValue Checks.rec1111 values n) 41 (Ore.integerRows 42 rows n) =
      Vector.replicate 1 0 := by native_decide

/-- Polynomial Ore divisibility by `S+3`. This also applies to any
rational multiple arising by a linear projection of a complex period. -/
theorem actual_geometric_remainder :
    Ore.remainder 1 (Ore.formalKernel 1 Checks.rec1111) 41 (Ore.formalRows 42 rows) =
      Vector.replicate 1 0 := by
  exact factor_of_cache 1 41 844 0 886 rows Checks.rec1111 values rfl
    (by native_decide) (by native_decide) exact_samples

end P10_A264947.Actual41
