import P10_A264947.ComponentFactors
import P10_A264947.Prefix52

namespace P10_A264947.Actual41
open Finset

private theorem satisfies_add (op : List (List ℤ)) {u v : ℕ → ℚ}
    (hu : Ore.Satisfies op u) (hv : Ore.Satisfies op v) :
    Ore.Satisfies op (fun k => u k + v k) := by
  intro n hn
  simp_rw [mul_add, sum_add_distrib]
  rw [hu n hn, hv n hn, add_zero]

private theorem residual_add (u v : ℕ → ℚ) (n : ℕ) :
    residualQ (fun k => u k+v k) n = residualQ u n + residualQ v n := by
  simp [residualQ, mul_add, sum_add_distrib]

/-- The analytic input of Appendix B: the five parts of the actual count
and their individual, concrete annihilators. Everything downstream of
these facts, including the joint 22/211 state selection, is proved here. -/
theorem countRecurrence_of_spectral_components (c4 c31 c22 c211 c1111 : ℕ → ℚ)
    (hsum : ∀ k : ℕ, 4 ≤ k → (a k : ℚ) = c4 k + c31 k + c22 k + c211 k + c1111 k)
    (h4 : Ore.Satisfies Checks.rec4 c4) (h31 : Ore.Satisfies compact31 c31)
    (h22 : Ore.Satisfies Checks.rec22 c22) (h211 : Ore.Satisfies compact211 c211)
    (h1111 : Ore.Satisfies Checks.rec1111 c1111) : CountRecurrence := by
  let pair := fun k => c22 k + c211 k
  let other := fun k => (c4 k + c31 k) + c1111 k
  have hp : Ore.Satisfies pairRows pair :=
    satisfies_add pairRows (type22_implies_pair _ h22) (compact211_implies_pair _ h211)
  apply countRecurrence_of_component_certificates (fun j => pair (4+j)) other
  · intro k hk
    rw [pairFrame_of_solution pair hp k hk, hsum k hk]
    dsimp [pair, other]
    ring
  · intro n hn
    change residualQ (fun k => (c4 k+c31 k)+c1111 k) n = 0
    rw [residual_add (fun k => c4 k+c31 k) c1111, residual_add c4 c31,
      type4_implies_residual _ h4 n hn, compact31_implies_residual _ h31 n hn,
      geometric_implies_residual _ h1111 n hn]
    norm_num
  · intro n hn
    exact embedded_kernel_annihilated n (by omega)

end P10_A264947.Actual41
