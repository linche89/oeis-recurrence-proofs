import P10_A264947.PairFrame
import P10_A264947.OreCertificate

namespace P10_A264947.Actual41

/-- Cache the order-20 divisor at the consecutive interpolation arguments
and their shifts. Repeated polynomial evaluations can reuse the same value. -/
private def kernelSamples : Vector (Vector ℤ 21) 4431 :=
  Vector.ofFn fun x : Fin 4431 => Vector.ofFn fun k : Fin 21 => evalRow (kernelRows.getD k []) x

def kernelValue (n j k : ℕ) : ℤ :=
  if h : k ≤ 20 then
    if h' : n+j < 4431 then kernelSamples[n+j][k] else evalRow (kernelRows.getD k []) (n+j)
  else 0

theorem kernelValue_eq (n j k : ℕ) : kernelValue n j k = Ore.integerKernel 20 kernelRows n j k := by
  unfold kernelValue Ore.integerKernel
  split <;> simp_all [kernelSamples]

theorem kernelRow_degrees : ∀ k : Fin 21, (kernelRows.getD k []).length ≤ 163 := by native_decide

end P10_A264947.Actual41
