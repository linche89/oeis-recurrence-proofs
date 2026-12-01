import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Integral polynomial relations among k+1 cleared rows of length k -/

namespace P10_A264947

/-- The free module of k polynomial coordinates has rank k. Consequently
k+1 rows satisfy a nonzero left relation over ℤ[X]. -/
theorem polynomial_left_dependence {k : ℕ} (H : Fin (k+1) → Fin k → Polynomial ℤ) :
    ∃ v : Fin (k+1) → Polynomial ℤ, v ≠ 0 ∧ ∀ j, ∑ i, v i * H i j = 0 := by
  classical
  have hd : ¬LinearIndependent (Polynomial ℤ) H := by
    intro h
    have hbad := h.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hbad
    omega
  obtain ⟨v, hzero, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨v, fun he => hi (congrFun he i), fun j => ?_⟩
  simpa using congrFun hzero j

end P10_A264947
