import P10_A264947.FactorSamples

namespace P10_A264947.Actual41

private theorem actual_degrees : ∀ k : Fin 42, (rows.getD k []).length ≤ 845 := by native_decide

private theorem actual_samples : ∀ n : Fin 4409,
    Ore.remainder 20 (kernelValue n) 22 (Ore.integerRows 42 rows n) = Vector.replicate 20 0 := by
  native_decide

/-- Characteristic-zero right-reduction certificate for P41 by K20. -/
theorem actual_kernel_remainder :
    Ore.remainder 20 (Ore.formalKernel 20 kernelRows) 22 (Ore.formalRows 42 rows) =
        Vector.replicate 20 0 := by
  apply Ore.formal_certificate 20 22 844 162 rows kernelRows actual_degrees kernelRow_degrees
  intro x
  simpa only [funext fun j => funext (kernelValue_eq x j)] using actual_samples x

end P10_A264947.Actual41
