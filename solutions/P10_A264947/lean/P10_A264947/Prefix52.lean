import P10_A264947.PackedCount
import P10_A264947.PairFrame

/-! Identification of the short proof's archived prefix with the *literal*
array count. The finite computation evaluates the proved packed-row algorithm. -/
namespace P10_A264947.Actual41

private theorem packed_prefix : ∀ i : Fin 52,
    (Packed.labelledPacked (i.val+1) : ℤ) = 24 * prefixCounts[i.val+1]! := by
  native_decide

/-- The first 52 input counts used in Appendix B have been derived from
the array definition, including its order-of-introduction condition. -/
theorem literal_prefix52 (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ 52) : (a k : ℤ) = prefixCounts[k]! := by
  have h := packed_prefix (⟨k-1, by omega⟩ : Fin 52)
  change (Packed.labelledPacked (k-1+1) : ℤ) = 24 * prefixCounts[k-1+1]! at h
  rw [show k-1+1 = k by omega, Packed.labelledPacked_spec k hk, labelledCount_eq k hk] at h
  push_cast at h
  omega

/-- All twelve initial residuals in the short verifier belong to the
literal count. At index eleven the last term used is `a 52`. -/
theorem literal_initial_residual (n : ℕ) (hn : n ≤ 11) : residual (fun k => (a k : ℤ)) n = 0 := by
  have small (k : ℕ) (hk : k ≤ 52) : (a k : ℤ) = prefixCounts[k]! := by
    cases k with
    | zero => native_decide
    | succ j => exact literal_prefix52 _ (by omega) hk
  have h := prefix_residual (⟨n, by omega⟩ : Fin 40)
  change residual (fun k => prefixCounts[k]!) n = 0 at h
  rw [← h]
  unfold residual
  congr 1
  apply List.map_congr_left
  intro j hj
  dsimp only
  rw [small (n+j) (by have := List.mem_range.mp hj; omega)]

/-- The actual initial values and both state dimensions are discharged.
The remaining inputs concern the analytic component decomposition and
the global annihilations in Appendix B. -/
theorem countRecurrence_of_component_certificates (v : PairState) (other : ℕ → ℚ)
    (hsplit : ∀ k ≥ 4, (a k : ℚ) = pairFrame k v + other k)
    (hother : ∀ n ≥ 4, residualQ other n = 0)
    (hfactor : ∀ n ≥ 12, LinearMap.range kernelFrame ≤ LinearMap.ker (observation pairFrame n)) :
    CountRecurrence :=
  countRecurrence_of_pair_frame v other literal_prefix52 hsplit hother hfactor

end P10_A264947.Actual41
