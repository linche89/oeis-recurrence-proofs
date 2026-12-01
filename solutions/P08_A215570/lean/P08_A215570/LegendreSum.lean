import P08_A215570.Legendre
import P08_A215570.Residue

namespace P08

open Finset PowerSeries

private abbrev PS := PowerSeries ℚ

private def legCoeff (n j : ℕ) : ℚ :=
  (-1)^j * (n.choose j : ℚ) * ((2*n-2*j).choose n : ℚ)

private lemma legendre_at_one (n : ℕ) :
    (∑ j ∈ range (n+1), C ((n.choose j : ℚ)^2) * (X : PS)^j * (2+X)^(n-j)) =
      ∑ j ∈ range (n/2+1), C (legCoeff n j) * (1+X : PS)^(n-2*j) := by
  have h := legendre_expansions n (1+X : PS)
  rw [show (1+X : PS)-1 = X by ring, show (1+X : PS)+1 = 2+X by ring] at h
  simpa only [legCoeff, map_pow, map_natCast, map_mul, map_neg, map_one] using h

private lemma monomial_difference (n j : ℕ) (hj : 2*j ≤ n) :
    coeff n ((1+X : PS)^(3*n+1) * (C (legCoeff n j) * (1+X : PS)^(n-2*j)) *
      ((2+X : PS)⁻¹)^(n+2)) =
    legCoeff n j * ((1/2 : ℚ) * (gbin (2*(n:ℚ)+1/2-j) (n+1) -
      gbin (2*(n:ℚ)-j) (n+1))) := by
  let m := 4*n+1-2*j
  let f := (1+X : PS)^m * ((2+X : PS)⁻¹)^(n+2)
  have h : (1+X : PS)^(3*n+1) * (C (legCoeff n j) * (1+X : PS)^(n-2*j)) *
      ((2+X : PS)⁻¹)^(n+2) = C (legCoeff n j) * f := by
    dsimp [f]
    rw [show m = (3*n+1)+(n-2*j) by dsimp [m]; omega, pow_add]
    ring
  rw [h, coeff_C_mul, ← coeff_succ_X_mul n f]
  have hx : X * f = (1+X : PS)^(m+1) * ((2+X : PS)⁻¹)^(n+2) -
      (1+X : PS)^m * ((2+X : PS)⁻¹)^(n+2) := by
    dsimp [f]; rw [pow_succ]; ring
  rw [hx, map_sub, residue_at_one (m+1) (n+1), residue_at_one m (n+1)]
  have hm : (m : ℚ) = 4*(n : ℚ)+1-2*j := by
    dsimp [m]
    push_cast [show 2*j ≤ 4*n+1 by omega]
    ring
  rw [Nat.cast_succ, hm, show (4*(n : ℚ)+1-2*j+1-1)/2 = 2*n+1/2-j by ring,
    show (4*(n : ℚ)+1-2*j-1)/2 = 2*n-j by ring]
  ring

/-- The transformed positive formula is exactly the difference of the two
terminating hypergeometric sums, including the normalizing factorials. -/
theorem mobius_eq_closedA (n : ℕ) :
    ((5*n).choose n : ℚ) * ((4*n).factorial : ℚ) /
      ((n.factorial : ℚ) * ((3*n+1).factorial : ℚ)) *
      (2^(n+2) * coeff n ((1+X : PS)^(3*n+1) *
        (∑ j ∈ range (n+1), C ((n.choose j : ℚ)^2) * X^j * (2+X)^(n-j)) *
        ((2+X : PS)⁻¹)^(n+2))) = closedA n := by
  rw [legendre_at_one, mul_sum, sum_mul, map_sum]
  unfold closedA u sigma
  rw [← sum_sub_distrib]
  simp only [mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  have h : 2*j ≤ n := by rw [mem_range] at hj; omega
  rw [monomial_difference n j h]
  unfold legCoeff F T
  rw [mul_assoc ((-1 : ℚ)^j) (n.choose j : ℚ), legendre_coeff_factorial n j h,
    Nat.cast_choose ℚ (show n ≤ 5*n by omega), show 5*n-n = 4*n by omega,
    pow_succ (2 : ℚ) (n+1)]
  simp only [add_zero]
  field_simp

end P08
