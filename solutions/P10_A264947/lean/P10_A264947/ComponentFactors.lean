import P10_A264947.OreAction
import P10_A264947.FrameSolutions
import P10_A264947.Factor28
import P10_A264947.Factor41
import P10_A264947.Type4Factor
import P10_A264947.Type31Factor
import P10_A264947.Type22Factor
import P10_A264947.Type211Factor
import P10_A264947.SpectralLeading
import P10_A264947.GeometricFactor

namespace P10_A264947.Actual41

theorem actual_satisfies_iff (u : ℕ → ℚ) :
    Ore.Satisfies rows u ↔ ∀ n ≥ 4, residualQ u n = 0 := by
  simp only [Ore.Satisfies, residualQ, table_shape.1]

theorem kernel_implies_pair (u : ℕ → ℚ) (hu : Ore.Satisfies kernelRows u) :
    Ore.Satisfies pairRows u :=
  Ore.satisfies_of_certificate 20 9 _ _ (by native_decide) (by native_decide)
    pair_kernel_remainder kernel_leading_ne u hu

theorem kernel_implies_residual (u : ℕ → ℚ) (hu : Ore.Satisfies kernelRows u) :
    ∀ n ≥ 4, residualQ u n = 0 :=
  (actual_satisfies_iff u).mp <| Ore.satisfies_of_certificate 20 22 _ _ table_shape.1
    (by native_decide) actual_kernel_remainder kernel_leading_ne u hu

theorem type4_implies_residual (u : ℕ → ℚ) (hu : Ore.Satisfies Checks.rec4 u) :
    ∀ n ≥ 4, residualQ u n = 0 :=
  (actual_satisfies_iff u).mp <| Ore.satisfies_of_certificate 5 37 _ _ table_shape.1
    (by native_decide) actual_type4_remainder head4 u hu

theorem compact31_implies_residual (u : ℕ → ℚ) (hu : Ore.Satisfies compact31 u) :
    ∀ n ≥ 4, residualQ u n = 0 :=
  (actual_satisfies_iff u).mp <| Ore.satisfies_of_certificate 20 22 _ _ table_shape.1
    (by native_decide) actual_compact31_remainder head31 u hu

theorem type22_implies_pair (u : ℕ → ℚ) (hu : Ore.Satisfies Checks.rec22 u) :
    Ore.Satisfies pairRows u :=
  Ore.satisfies_of_certificate 12 17 _ _ (by native_decide) (by native_decide)
    pair_type22_remainder head22 u hu

theorem compact211_implies_pair (u : ℕ → ℚ) (hu : Ore.Satisfies compact211 u) :
    Ore.Satisfies pairRows u :=
  Ore.satisfies_of_certificate 20 9 _ _ (by native_decide) (by native_decide)
    pair_compact211_remainder head211 u hu

theorem geometric_implies_residual (u : ℕ → ℚ) (hu : Ore.Satisfies Checks.rec1111 u) :
    ∀ n ≥ 4, residualQ u n = 0 :=
  (actual_satisfies_iff u).mp <| Ore.satisfies_of_certificate 1 41 _ _ table_shape.1
    (by native_decide) actual_geometric_remainder (by simp [Checks.rec1111, evalRow]) u hu

/-- All states of the archived common right factor are killed by the
actual order-41 operator when propagated by the order-28 frame. -/
theorem embedded_kernel_annihilated :
    ∀ n ≥ 4, LinearMap.range kernelFrame ≤ LinearMap.ker (observation pairFrame n) :=
  kernelFrame_annihilated kernel_implies_pair kernel_implies_residual

end P10_A264947.Actual41
