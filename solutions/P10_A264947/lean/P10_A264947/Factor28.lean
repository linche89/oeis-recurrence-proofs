import P10_A264947.FactorSamples

namespace P10_A264947.Actual41

private theorem pair_degrees : ∀ k : Fin 29, (pairRows.getD k []).length ≤ 286 := by native_decide

private theorem pair_samples : ∀ n : Fin 1744,
    Ore.remainder 20 (kernelValue n) 9 (Ore.integerRows 29 pairRows n) = Vector.replicate 20 0 := by
  native_decide

/-- Characteristic-zero right-reduction certificate for Λ28 by K20. -/
theorem pair_kernel_remainder :
    Ore.remainder 20 (Ore.formalKernel 20 kernelRows) 9 (Ore.formalRows 29 pairRows) =
        Vector.replicate 20 0 := by
  apply Ore.formal_certificate 20 9 285 162 pairRows kernelRows pair_degrees kernelRow_degrees
  intro x
  simpa only [funext fun j => funext (kernelValue_eq x j)] using pair_samples x

end P10_A264947.Actual41
