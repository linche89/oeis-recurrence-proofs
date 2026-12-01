import P09_A215562.RowChange
import P09_A215562.Positive
import P09_A215562.Euler
import P08_A215570.BinomialKernel

namespace P09
open Finset PowerSeries

private noncomputable abbrev I : PowerSeries ℚ := (1-X)⁻¹

private theorem integral_cancel (q t : ℕ) (ht : t ≤ q) :
    I^q * (1-X)^t = I^(q-t) := by
  have hi : I*(1-X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
  conv_lhs => rw [show q = q-t+t by omega, pow_add]
  rw [mul_assoc, ← mul_pow, hi, one_pow, mul_one]

private theorem coeff_linear_binomial (d i : ℕ) :
    coeff i ((1+2*X : PowerSeries ℚ)^d) = (d.choose i : ℚ)*2^i := by
  have bin : coeff i ((1+X : PowerSeries ℚ)^d) = (d.choose i : ℚ) := by
    simpa only [← Polynomial.coe_X, ← Polynomial.coe_one, ← Polynomial.coe_add,
      ← Polynomial.coe_pow, Polynomial.coeff_coe] using Polynomial.coeff_one_add_X_pow ℚ d i
  have e := PowerSeries.coeff_rescale ((1+X : PowerSeries ℚ)^d) (2 : ℚ) i
  simpa [map_pow, map_add, PowerSeries.rescale_X, map_ofNat, bin, mul_comm] using e

theorem term_coeff (d q k : ℕ) :
    coeff k ((1+2*X : PowerSeries ℚ)^d * I^q) =
      ∑ i ∈ range (k+1), (d.choose i : ℚ)*2^i*negBin q (k-i) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun i _ => by
    rw [coeff_linear_binomial, P08.coeff_inv_one_sub_pow]; rfl

private noncomputable def rowTerm (n s t : ℕ) : PowerSeries ℚ :=
  if 3*s+2*t ≤ n then
    C (rFactor n s t) * X^(s+t) * (1+2*X)^(n-3*s-2*t) * (1-X)^t else 0

private theorem rowTerm_sum (n : ℕ) :
    rowR n (X : PowerSeries ℚ) =
      ∑ s ∈ range (n/3+1), ∑ t ∈ range (n/2+1), rowTerm n s t := rfl

private theorem extract_term {n s t l : ℕ} (hl : l < n) (hb : 3*s+2*t ≤ n) :
    coeff (n-1-l) (I^(2*n) * rowTerm n s t) =
      if l < n-s-t then rFactor n s t *
        ∑ i ∈ range (n-s-t-l), ((n-3*s-2*t).choose i : ℚ)*2^i*
          negBin (2*n-t) (n-s-t-1-l-i) else 0 := by
  unfold rowTerm
  rw [if_pos hb]
  rw [show I^(2*n) * (C (rFactor n s t) * X^(s+t)*(1+2*X)^(n-3*s-2*t)*(1-X)^t) =
      C (rFactor n s t) * (((1+2*X)^(n-3*s-2*t)*(I^(2*n)*(1-X)^t))*X^(s+t)) by ring]
  rw [integral_cancel _ _ (by omega), coeff_C_mul, coeff_mul_X_pow']
  by_cases h : l < n-s-t
  · rw [if_pos h, if_pos (by omega), term_coeff]
    rw [show n-1-l-(s+t) = n-s-t-1-l by omega,
      show n-s-t-1-l+1 = n-s-t-l by omega]
  · rw [if_neg h, if_neg (by omega), mul_zero]

/-- Collect the coefficient in the row polynomial before summing over l in
the positive triple sum. -/
theorem posA_eq_row (n : ℕ) :
    posA n = ∑ l ∈ range n, Bnl n l * coeff (n-1-l) (I^(2*n)*rowR n (X : PowerSeries ℚ)) := by
  rw [rowTerm_sum]
  simp only [mul_sum, map_sum]
  rw [sum_comm (s := range n)]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm (s := range n)]
  refine sum_congr rfl fun t _ => ?_
  by_cases hb : 3*s+2*t ≤ n
  · rw [if_pos hb]
    change rFactor n s t * _ = _
    rw [mul_sum]
    symm
    calc
      _ = ∑ l ∈ range (n-s-t), Bnl n l * coeff (n-1-l) (I^(2*n)*rowTerm n s t) := by
        symm
        apply sum_subset (range_mono (by omega))
        intro l hl ho
        rw [extract_term (mem_range.mp hl) hb, if_neg (mem_range.mpr.mt ho), mul_zero]
      _ = _ := by
        refine sum_congr rfl fun l hl => ?_
        rw [extract_term (by have := mem_range.mp hl; omega) hb, if_pos (mem_range.mp hl)]
        ring
  · simp [hb, rowTerm]


private theorem rowJ_eq_series (n : ℕ) : rowJ n (X : PowerSeries ℚ) = Jseries n := by
  ext k
  change coeff k (∑ i ∈ range (n+1), (n.choose i : PowerSeries ℚ)^2 * X^i) = _
  simp only [map_sum, Jseries, coeff_mk]
  have term (i : ℕ) : coeff k ((n.choose i : PowerSeries ℚ)^2 * X^i) =
      if i = k then (n.choose i : ℚ)^2 else 0 := by
    rw [show (n.choose i : PowerSeries ℚ)^2 = C ((n.choose i : ℚ)^2) by simp]
    rw [coeff_C_mul_X_pow]
    by_cases hki : k = i <;> simp [hki, eq_comm]
  simp_rw [term]
  by_cases hk : k ≤ n
  · simp [sum_ite_eq', mem_range.mpr (by omega : k < n+1)]
  · simp [sum_ite_eq', Nat.choose_eq_zero_of_lt (by omega : n < k)]

private theorem transformed_coeff (n k : ℕ) :
    (n+k+1 : ℚ)^2 *
        (3*coeff k ((1-X)*risingSeries (n+1)) - coeff k (risingSeries n)) =
      (2*(n:ℚ)+2)*(n+1+3*k)*(((n+1+k).choose k : ℚ))^2 := by
  cases k with
  | zero => simp [risingSeries, coeff_zero_eq_constantCoeff_apply]; ring
  | succ k =>
    rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul]
    simp only [risingSeries, coeff_mk, Nat.cast_succ]
    let M := ((n+1)+(k+1)).choose (k+1)
    let A := ((n+1)+k).choose k
    let B := (n+(k+1)).choose (k+1)
    have ea : ((n:ℚ)+k+2)*A = ((k:ℚ)+1)*M := by
      have h := Nat.add_one_mul_choose_eq (n+1+k) k
      dsimp [A,M]
      convert (show (((n+1+k:ℕ):ℚ)+1)*((n+1+k).choose k:ℚ) =
          ((n+1+k+1).choose (k+1) : ℚ)*((k:ℚ)+1) by exact_mod_cast h) using 1 <;> push_cast <;> ring
    have eb : ((n:ℚ)+k+2)*B = ((n:ℚ)+1)*M := by
      have h := Nat.choose_mul_succ_eq (n+(k+1)) (k+1)
      rw [show n+(k+1)+1-(k+1) = n+1 by omega, show n+(k+1)+1=n+1+(k+1) by omega] at h
      have eq : (B:ℚ)*((n:ℚ)+1+(k+1)) = (M:ℚ)*(n+1) := by dsimp [B,M]; exact_mod_cast h
      linear_combination eq
    change _ * (3*((M:ℚ)^2-(A:ℚ)^2)-(B:ℚ)^2) = _*( _ )*(M:ℚ)^2
    have ea2 := congrArg (fun a : ℚ => a^2) ea
    have eb2 := congrArg (fun a : ℚ => a^2) eb
    linear_combination -3*ea2 - eb2

/-- The coefficients remaining after Euler's transformation (paper, Eq. 15). -/
theorem rowR_coeff_of_J {n : ℕ} (hn : 0 < n)
    (h : (2*(n : PowerSeries ℚ))*rowR n X =
      3*rowJ n X + (X-1)*rowJ (n-1) X) (k : ℕ) :
    coeff k (I^(2*n)*rowR n X) =
      ((n:ℚ)+3*k)/((n:ℚ)+k)^2 * ((n+k).choose k : ℚ)^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one, rowJ_eq_series, euler_binomial_square] at h
  let W : PowerSeries ℚ := 1-X
  have cancel (j : ℕ) : I^j*W^j=1 := by
    rw [← mul_pow, show I*W=1 from PowerSeries.inv_mul_cancel _ (by simp), one_pow]
  have hc : C (2*((m:ℚ)+1))*(I^(2*(m+1))*rowR (m+1) X) =
      C 3*(W*risingSeries (m+1)) - risingSeries m := by
    have t := congrArg (I^(2*(m+1)) * ·) h
    have neg : (X-1 : PowerSeries ℚ) = -W := by dsimp [W]; ring
    rw [neg] at t
    change I^_ * (_*_) = I^_ * (3*(W^(_+1)*_) + -W*(W^_*_)) at t
    simp only [Nat.cast_succ] at t
    simp only [map_mul, map_add, map_one, map_natCast, map_ofNat]
    rw [show (3 : PowerSeries ℚ) = C (3:ℚ) by exact (map_ofNat C 3).symm] at t
    calc
      _ = I^(2*(m+1)) * (2*((m:PowerSeries ℚ)+1)*rowR (m+1) X) := by ring
      _ = _ := by
        rw [t, mul_add, pow_succ W (2*(m+1))]
        have low : W*W^(2*m+1) = W^(2*(m+1)) := by rw [← pow_succ']; congr 1
        rw [show I^(2*(m+1)) * (C 3 * (W^(2*(m+1))*W * risingSeries (m+1))) =
          C 3 * ((I^(2*(m+1))*W^(2*(m+1))) * (W*risingSeries (m+1))) by ring,
          show I^(2*(m+1)) * (-W * (W^(2*m+1) * risingSeries m)) =
            -((I^(2*(m+1))*(W*W^(2*m+1)))*risingSeries m) by ring,
          low,cancel, map_ofNat]
        ring
  have c := congrArg (coeff k) hc
  rw [coeff_C_mul, map_sub, coeff_C_mul] at c
  have e := transformed_coeff m k
  change _ = 3*coeff k ((1-X)*risingSeries (m+1)) - coeff k (risingSeries m) at c
  rw [← c] at e
  have h1 : (m:ℚ)+1 ≠ 0 := by positivity
  have h2 : (m:ℚ)+1+k ≠ 0 := by positivity
  push_cast
  field_simp
  apply mul_left_cancel₀ (show 2*((m:ℚ)+1) ≠ 0 by positivity)
  linear_combination e

/-- Collapse the positive formula to the single sum over its full support. -/
theorem row_collapse (n : ℕ) (hn : 0 < n) : posA n = S n := by
  rw [posA_eq_row, S, if_neg hn.ne']
  refine sum_congr rfl fun l hl => ?_
  have hlt := mem_range.mp hl
  rw [Bnl_eq_halfBinom hlt, rowR_coeff_of_J hn (rowR_eq_J n hn X)]
  have e1 : ((n-1-l : ℕ) : ℚ) = (n:ℚ)-1-l := by
    exact_mod_cast (show ((n-1-l:ℕ):ℤ) = (n:ℤ)-1-l by omega)
  have e2 : n+(n-1-l) = 2*n-1-l := by omega
  rw [e2, e1]
  unfold W
  rw [show (n:ℚ)+3*(n-1-l) = 4*n-3-3*l by ring,
      show (n:ℚ)+(n-1-l) = 2*n-1-l by ring]
  ring

end P09

