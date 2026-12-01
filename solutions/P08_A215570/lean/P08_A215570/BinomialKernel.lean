import P08_A215570.Defs
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace P08

open PowerSeries Finset

theorem coeff_inv_one_sub_pow (q j : ℕ) :
    coeff j (((1-X : PowerSeries ℚ)⁻¹)^q) = ((q+j-1).choose j : ℚ) := by
  have hunit : (1-X : PowerSeries ℚ)*(1-X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hinv : ((1-X : PowerSeries ℚ)⁻¹)^q = (invOneSubPow ℚ q).val := by
    have h := (invOneSubPow ℚ q).val_inv
    rw [invOneSubPow_inv_eq_one_sub_pow] at h
    calc
      _ = (invOneSubPow ℚ q).val * (1-X)^q * ((1-X)⁻¹)^q := by rw [h, one_mul]
      _ = _ := by rw [mul_assoc, ← mul_pow, hunit, one_pow, mul_one]
  rw [hinv]
  cases q with
  | zero =>
    cases j with
    | zero => simp [invOneSubPow_zero]
    | succ j => simp [invOneSubPow_zero]
  | succ q =>
    rw [invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, Nat.choose_symm_add]
    congr 2
    omega

/-- Coefficients of (1+x)^p/(1−x)^q, including the constant case q=0. -/
theorem binomial_kernel_coeff (p q k : ℕ) :
    coeff k ((1+X : PowerSeries ℚ)^p * ((1-X : PowerSeries ℚ)⁻¹)^q) =
      ∑ i ∈ range (k+1), (p.choose i : ℚ) * ((q+(k-i)-1).choose (k-i) : ℚ) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_inv_one_sub_pow]
  have e := Polynomial.coeff_one_add_X_pow ℚ p i
  rw [← Polynomial.coeff_coe] at e
  simpa using congrArg (· * (((q+(k-i)-1).choose (k-i)) : ℚ)) e

end P08
