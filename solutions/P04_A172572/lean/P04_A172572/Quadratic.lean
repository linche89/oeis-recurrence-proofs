import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.LinearCombination

open Finset MvPolynomial

namespace P04_A172572

/-- In a squarefree row containing i, the other entry lies in any column except i. -/
theorem pderiv_esymm_two (i : Fin 6) :
    pderiv i (esymm (Fin 6) ℚ 2) = (∑ j : Fin 6, X j) - X i := by
  classical
  have h := mul_esymm_eq_sum (Fin 6) ℚ 2
  rw [show ((antidiagonal 2).filter fun a : ℕ × ℕ => a.1 < 2) = {(0,2),(1,1)} by decide] at h
  simp [psum] at h
  have hs : pderiv i (∑ j : Fin 6, (X j : MvPolynomial (Fin 6) ℚ)) = 1 := by
    simp [pderiv_X, Pi.single_apply]
  have hp : pderiv i (∑ j : Fin 6, (X j : MvPolynomial (Fin 6) ℚ)^2) = X i + X i := by
    simp [pow_two, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, mul_ite, Finset.sum_add_distrib]
  apply mul_left_cancel₀ (show (2 : MvPolynomial (Fin 6) ℚ) ≠ 0 by
    simpa only [map_ofNat, map_zero] using ((C_injective (Fin 6) ℚ).ne (by decide : (2 : ℚ) ≠ 0) : (C 2 : MvPolynomial (Fin 6) ℚ) ≠ C 0))
  norm_num at h
  rw [two_mul] at h
  have hd := congrArg (pderiv i) h
  simp [Derivation.leibniz, smul_eq_mul, hs, hp] at hd
  linear_combination hd

end P04_A172572
