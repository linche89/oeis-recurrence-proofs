import P08_A215570.Positive

namespace P08
open Finset PowerSeries

private abbrev PS := PowerSeries ℚ
private noncomputable def D : PS := 2 + X
private noncomputable def Y : PS := X * D⁻¹

private lemma D_unit : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp only [D, map_add, map_ofNat, constantCoeff_X, add_zero]; norm_num)

private lemma D_cancel {a b : ℕ} (h : b ≤ a) :
    D^a * (D⁻¹)^b = D^(a-b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, mul_assoc, ← mul_pow, D_unit]
  simp

private lemma D_cancel' {a b : ℕ} (h : a ≤ b) :
    D^a * (D⁻¹)^b = (D⁻¹)^(b-a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, ← mul_assoc, ← mul_pow, D_unit]
  simp

private lemma coeff_D (a k : ℕ) :
    coeff k (D^a) = (2:ℚ)^(a-k) * a.choose k := by
  have e : D = ((Polynomial.X + Polynomial.C (2:ℚ) : Polynomial ℚ) : PS) := by
    rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, map_ofNat]
    exact add_comm (2:PS) X
  rw [e, ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]

/-- Effect of the substitution x=u/(2+u) on an individual monomial of the numerator. -/
private lemma mobius_monomial_general (k p i : ℕ) (hp : 0 < p) :
    coeff k (D^(k+p-1) * Y^i) =
      if i ≤ k then (2:ℚ)^(p-1) * (p+(k-i)-1).choose (k-i) else 0 := by
  rw [Y, mul_pow, mul_left_comm, coeff_X_pow_mul']
  split_ifs with hi
  · rw [D_cancel (by omega), coeff_D, show k+p-1-i-(k-i) = p-1 by omega,
      show k+p-1-i = p+(k-i)-1 by omega]
  · rfl

private lemma mobius_monomial {n : ℕ} (h : 0 < n) (k : ℕ) :
    coeff n (D^(3*n-1) * Y^k) =
      if k ≤ n then (2:ℚ)^(2*n-1) * (3*n-1-k).choose (n-k) else 0 := by
  rw [show 3*n=n+2*n by omega, mobius_monomial_general n (2*n) k (by omega)]
  split_ifs with hk
  · rw [show 2*n+(n-k)-1=n+2*n-1-k by omega]
  · rfl

private lemma one_add_Y : 1+Y = 2*(1+X)*D⁻¹ := by
  calc 1+Y = (D+X)*D⁻¹ := by rw [Y, add_mul, D_unit]
    _ = _ := by unfold D; ring

private def posCore (n : ℕ) : ℚ :=
  ∑ j ∈ range (n+1), (n.choose j : ℚ)^2 * ∑ i ∈ range (n-j+1),
    ((3*n+1).choose i : ℚ) * (2*n+(n-j-i)-1).choose (n-j-i)

private noncomputable def J (n : ℕ) (y : PS) : PS :=
  ∑ j ∈ range (n+1), C ((n.choose j : ℚ)^2) * y^j

private lemma binomial_series (y : PS) (a : ℕ) :
    (1+y)^a = ∑ i ∈ range (a+1), C (a.choose i : ℚ) * y^i := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- A binomial numerator divided by (1-x)^p, after x=u/(2+u). -/
theorem binomial_mobius (k p a : ℕ) (hp : 0 < p) (ha : k+p-1 ≤ a) :
    (∑ i ∈ range (k+1), (a.choose i : ℚ) * (p+(k-i)-1).choose (k-i)) =
      2^(a-(p-1)) * coeff k ((1+X : PS)^a * ((2+X : PS)⁻¹)^(a-(k+p-1))) := by
  let f (i : ℕ) := (a.choose i : ℚ) * coeff k (D^(k+p-1) * Y^i)
  have hc : coeff k (D^(k+p-1)*(1+Y)^a) = ∑ i ∈ range (a+1), f i := by
    rw [binomial_series, mul_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, coeff_C_mul]
  have cut : (∑ i ∈ range (k+1), f i) = ∑ i ∈ range (a+1), f i :=
    sum_subset (range_mono (by omega)) fun i _ hi => by
      have := mem_range.not.mp hi
      simp [f, mobius_monomial_general _ _ _ hp, show ¬ i ≤ k by omega]
  have hsum : (∑ i ∈ range (k+1), f i) =
      2^(p-1) * ∑ i ∈ range (k+1), (a.choose i : ℚ) * (p+(k-i)-1).choose (k-i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [f, mobius_monomial_general _ _ _ hp, if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]
    ring
  have hpow : D^(k+p-1)*(1+Y)^a = C ((2:ℚ)^a) * ((1+X)^a * (D⁻¹)^(a-(k+p-1))) := by
    rw [one_add_Y, mul_pow, mul_pow, map_pow, map_ofNat, ← D_cancel' ha]
    ring
  rw [← cut, hsum, hpow, coeff_C_mul] at hc
  apply mul_left_cancel₀ (pow_ne_zero (p-1) (by norm_num : (2:ℚ) ≠ 0))
  rw [← hc, ← mul_assoc, ← pow_add, show p-1+(a-(p-1))=a by omega]
  rfl

private lemma mobius_expand (n : ℕ) :
    coeff n (D^(3*n-1) * (1+Y)^(3*n+1) * J n Y) =
      ∑ j ∈ range (n+1), (n.choose j : ℚ)^2 * ∑ i ∈ range (3*n+1+1),
        ((3*n+1).choose i : ℚ) * coeff n (D^(3*n-1) * Y^(j+i)) := by
  simp only [J, binomial_series, mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show D^(3*n-1) * (C ((3*n+1).choose i : ℚ) * Y^i) *
      (C ((n.choose j : ℚ)^2) * Y^j) =
    C ((n.choose j : ℚ)^2) * (C ((3*n+1).choose i : ℚ) *
      (D^(3*n-1) * Y^(j+i))) by rw [pow_add]; ring]
  rw [coeff_C_mul, coeff_C_mul]

private lemma mobius_finite {n : ℕ} (hn : 0 < n) :
    coeff n (D^(3*n-1) * (1+Y)^(3*n+1) * J n Y) = 2^(2*n-1) * posCore n := by
  have row (j : ℕ) (hj : j ≤ n) :
      (∑ i ∈ range (3*n+1+1), ((3*n+1).choose i : ℚ) * coeff n (D^(3*n-1) * Y^(j+i))) =
        2^(2*n-1) * ∑ i ∈ range (n-j+1), ((3*n+1).choose i : ℚ) *
          (2*n+(n-j-i)-1).choose (n-j-i) := by
    let f (i : ℕ) := ((3*n+1).choose i : ℚ) * coeff n (D^(3*n-1) * Y^(j+i))
    change (∑ i ∈ range (3*n+1+1), f i) = _
    have hs : (∑ i ∈ range (n-j+1), f i) = ∑ i ∈ range (3*n+1+1), f i :=
      sum_subset (range_mono (by omega)) fun i _ hout => by
        have := mem_range.not.mp hout
        simp [f, mobius_monomial hn, show ¬ j+i ≤ n by omega]
    rw [← hs, Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    simp only [f, mobius_monomial hn, if_pos (by omega : j+i ≤ n),
      show n-(j+i)=n-j-i by omega, show 3*n-1-(j+i)=2*n+(n-j-i)-1 by omega]
    ring
  rw [mobius_expand, posCore, Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [row j (by simpa using hj)]
  ring

/-- The transformed numerator families all have the same denominator (2+u)^(n+2). -/
private noncomputable def legSum (n : ℕ) : PS :=
  ∑ j ∈ range (n+1), C ((n.choose j : ℚ)^2) * X^j * D^(n-j)

private lemma mobius_factor {n : ℕ} (hn : 0 < n) :
    D^(3*n-1) * (1+Y)^(3*n+1) * J n Y =
      C ((2:ℚ)^(3*n+1)) * ((1+X)^(3*n+1) * legSum n * (D⁻¹)^(n+2)) := by
  rw [one_add_Y]
  simp only [J, legSum, Y, mul_sum, sum_mul, mul_pow, map_pow, map_ofNat]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by simpa using hj
  have e : D^(3*n-1) * (D⁻¹)^(3*n+1) * (D⁻¹)^j = D^(n-j) * (D⁻¹)^(n+2) := by
    rw [D_cancel' (by omega), D_cancel' (by omega : n-j ≤ n+2), ← pow_add]
    congr 1
    omega
  linear_combination (2:PS)^(3*n+1)*(1+X)^(3*n+1)*(C (n.choose j : ℚ))^2*X^j * e

/-- The usual change of coefficient for the linear fractional substitution, obtained by
expanding a finite numerator. The expression on the right is a series at t=1 with u=t-1. -/
theorem posA_mobius {n : ℕ} (hn : 0 < n) :
    posA n = ((5*n).choose n : ℚ) * ((4*n).factorial : ℚ) /
      ((n.factorial : ℚ) * ((3*n+1).factorial : ℚ)) *
      (2^(n+2) * coeff n ((1+X : PS)^(3*n+1) *
        (∑ j ∈ range (n+1), C ((n.choose j : ℚ)^2) * X^j * (2+X)^(n-j)) *
        ((2+X : PS)⁻¹)^(n+2))) := by
  change _ * posCore n = _ * _
  congr 1
  have h := mobius_finite hn
  rw [mobius_factor hn, coeff_C_mul] at h
  change posCore n = 2^(n+2) * coeff n ((1+X : PS)^(3*n+1)*legSum n*(D⁻¹)^(n+2))
  apply mul_left_cancel₀ (pow_ne_zero (2*n-1) (by norm_num : (2:ℚ) ≠ 0))
  rw [← h, ← mul_assoc, ← pow_add, show 2*n-1+(n+2)=3*n+1 by omega]

end P08
