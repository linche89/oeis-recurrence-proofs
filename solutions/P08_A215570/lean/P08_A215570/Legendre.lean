import P08_A215570.Defs

namespace P08

open Finset Polynomial

/-- Compare the coefficient of z^n in ((z+t)^2-1)^n, first splitting into
the two linear factors and then expanding in powers of z+t. This is the
Rodrigues expansion with its factor 2^(-n) removed. -/
theorem legendre_expansions {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    (∑ j ∈ range (n+1), (n.choose j : R)^2 * (t-1)^j * (t+1)^(n-j)) =
      ∑ j ∈ range (n/2+1), (-1 : R)^j * (n.choose j : R) * ((2*n-2*j).choose n : R) *
        t^(n-2*j) := by
  let z : R[X] := X
  have hpol : (z+C (t+1)) * (z+C (t-1)) = C (-1) + (z+C t)^2 := by
    simp only [map_add, map_sub, map_neg, map_one]; ring
  calc
    _ = ((z+C (t+1))^n * (z+C (t-1))^n).coeff n := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl (fun j hj => ?_)
      have h : j ≤ n := by rw [mem_range] at hj; omega
      simp only [z, coeff_X_add_C_pow, Nat.choose_symm h, Nat.sub_sub_self h]
      ring
    _ = ((C (-1) + (z+C t)^2)^n).coeff n := by rw [← mul_pow, hpol]
    _ = ∑ j ∈ range (n+1), (-1 : R)^j * (n.choose j : R) * ((2*n-2*j).choose n : R) *
        t^(n-2*j) := by
      rw [add_pow, finsetSum_coeff]
      refine sum_congr rfl (fun j hj => ?_)
      have h : j ≤ n := by rw [mem_range] at hj; omega
      rw [← C_eq_natCast, coeff_mul_C, ← C_pow, coeff_C_mul, ← pow_mul,
        show 2*(n-j) = 2*n-2*j by omega]
      simp only [z, coeff_X_add_C_pow, show 2*n-2*j-n = n-2*j by omega]
      ring
    _ = _ := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j hj hj'
      simp only [mem_range] at hj hj'
      rw [Nat.choose_eq_zero_of_lt (show 2*n-2*j < n by omega), Nat.cast_zero, mul_zero, zero_mul]

theorem legendre_coeff_factorial (n j : ℕ) (h : 2*j ≤ n) :
    (n.choose j : ℚ) * ((2*n-2*j).choose n : ℚ) =
      ((2*n-2*j).factorial : ℚ) / ((j.factorial : ℚ) * ((n-j).factorial : ℚ) *
        ((n-2*j).factorial : ℚ)) := by
  rw [Nat.cast_choose ℚ (show j ≤ n by omega), Nat.cast_choose ℚ (show n ≤ 2*n-2*j by omega),
    show 2*n-2*j-n = n-2*j by omega]
  field_simp

end P08
