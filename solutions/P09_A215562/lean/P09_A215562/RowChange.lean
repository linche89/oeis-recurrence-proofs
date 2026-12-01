import P09_A215562.RowWeights
import P09_A215562.Lucas

/-!
# Constant-term evaluation of the row polynomial

For a circular word, a single step contributes `1 + 2v + w` and a double step
contributes `v(1-v) + v/w`. Equal numbers of positive and negative powers of
`w` give the balanced weights. Set `w = y²/(y+v)` and expand in `u = 1/y`.
Multiplication by the logarithmic Jacobian `2 - (1+vu)⁻¹` preserves the
constant term. The lemma `extract` verifies this on individual monomials.

After scaling single steps by `u` and double steps by `u²`, the two roots of the
quadratic are ordinary power series in `u`. One is `(1+u)(1+vu)`. The other
is divisible by `u²`, so its nth power contributes zero at degree n for n > 0.
The two adjacent coefficients of the first root give the binomial-square formula.
-/

namespace P09.RowChange
open Finset PowerSeries
variable {R : Type*} [CommRing R]

private noncomputable def invLin (v : R) : PowerSeries R :=
  rescale (-v) (mk 1)
private noncomputable def lin (v : R) : PowerSeries R := 1+C v*X
private noncomputable def jac (v : R) : PowerSeries R := 2-invLin v

private theorem inverse_eq (v : R) : invLin v * lin v = 1 := by
  have h := congrArg (rescale (-v)) (mk_one_mul_one_sub_eq_one R)
  simpa [invLin, lin] using h

private theorem coeff_inv (v : R) (a k : ℕ) :
    coeff k (invLin v ^ (a+1)) = (-v)^k * ((a+k).choose a : R) := by
  rw [invLin, ← map_pow, coeff_rescale, mk_one_pow_eq_mk_choose_add, coeff_mk]

private theorem jac_zeroth (v : R) : coeff 0 (jac v) = 1 := by
  change coeff 0 (2-invLin v) = 1
  rw [map_sub, show (2:PowerSeries R)=1+1 by norm_num, map_add,
    ← pow_one (invLin v), coeff_inv v 0 0]
  simp

private theorem jac_cancels (v : R) (k : ℕ) :
    coeff (k+1) (invLin v ^ (k+1) * jac v) = 0 := by
  rw [jac, mul_sub, ← pow_succ, map_sub, mul_two, map_add,
     coeff_inv v k (k+1), coeff_inv v (k+1) (k+1)]
  have e : ((k+1)+(k+1)).choose (k+1) = (k+(k+1)).choose k + (k+(k+1)).choose k := by
    rw [show (k+1)+(k+1)=(k+(k+1))+1 by omega, Nat.choose_succ_succ,
      ← Nat.choose_symm (show k ≤ k+(k+1) by omega),
      show k+(k+1)-k=k+1 by omega]
  rw [e, Nat.cast_add]
  ring

/-- Constant-term substitution w=y²/(y+v), with the local parameter u=1/y. A term w^(r−s)
is multiplied by u^n and by the logarithmic Jacobian. Only r=s survives. -/
private theorem extract (v : R) (n r s : ℕ) (hr : r ≤ n+s) :
    coeff n (X^(n+s-r) * ((invLin v)^r * (lin v)^s * jac v)) =
      if r=s then 1 else 0 := by
  rw [coeff_X_pow_mul']
  rcases lt_trichotomy r s with h|h|h
  · simp [show ¬ n+s-r ≤ n by omega, h.ne]
  · subst r
    simp [← mul_pow, inverse_eq, jac_zeroth]
  · obtain ⟨d, hd⟩ : ∃ d, r = s+(d+1) := ⟨r-s-1, by omega⟩
    have cancel : invLin v ^ r * lin v ^ s = invLin v ^ (d+1) := by
      rw [hd, add_comm, pow_add, mul_assoc, ← mul_pow, inverse_eq]
      simp
    rw [if_pos (by omega), show n-(n+s-r)=d+1 by omega, cancel, jac_cancels, if_neg h.ne']

private noncomputable def A (v : R) : PowerSeries R := invLin v + C (1+2*v)*X
private noncomputable def B (v : R) : PowerSeries R :=
  C v * X^3 * lin v + C (v*(1-v))*X^2

private def mark (v : R) (a b r s : ℕ) : R :=
  (a.choose r : R)*(b.choose s : R)*(1+2*v)^(a-r)*(v*(1-v))^(b-s)*v^s

private theorem power_group (v : R) (a b r s : ℕ) (hr : r ≤ a) (hs : s ≤ b) :
    jac v *
      ((invLin v ^ r * (C (1+2*v)*X)^(a-r) * (a.choose r : PowerSeries R)) *
       ((C v * X^3 * lin v)^s * (C (v*(1-v))*X^2)^(b-s) * (b.choose s : PowerSeries R))) =
      C (mark v a b r s) * (X^(a+2*b+s-r) * (invLin v^r * lin v^s * jac v)) := by
  have exp : (a-r)+(3*s)+(2*(b-s))=a+2*b+s-r := by omega
  simp only [mark, map_mul, map_pow, map_natCast, mul_pow, ← pow_mul]
  rw [← exp, pow_add, pow_add]
  ring

private theorem balanced (v : R) (a b : ℕ) :
    coeff (a+2*b) (jac v * (A v ^ a * B v ^ b)) = balancedWeight v a b := by
  rw [A, B, add_pow (invLin v), add_pow (C v * X^3 * lin v)]
  simp only [sum_mul, mul_sum, map_sum]
  rw [sum_comm]
  unfold balancedWeight
  apply sum_congr rfl
  intro r hr
  have hr' : r ≤ a := Nat.le_of_lt_succ (mem_range.mp hr)
  have line (s : ℕ) (hs : s ∈ range (b+1)) :
      coeff (a+2*b) (jac v *
        ((invLin v ^ r * (C (1+2*v)*X)^(a-r) * (a.choose r : PowerSeries R)) *
         ((C v * X^3 * lin v)^s * (C (v*(1-v))*X^2)^(b-s) * (b.choose s : PowerSeries R)))) =
      if r=s then mark v a b r s else 0 := by
    rw [power_group _ _ _ _ _ hr' (Nat.le_of_lt_succ (mem_range.mp hs)), coeff_C_mul,
      extract _ _ _ _ (by omega)]
    split_ifs <;> simp
  rw [sum_congr rfl line, sum_ite_eq]
  by_cases h : r ≤ b
  · simp [mark, h]
  · simp [h, Nat.choose_eq_zero_of_lt (by omega : b < r)]

private noncomputable def plusRoot (v : R) : PowerSeries R := (1+X)*lin v
private noncomputable def minusRoot (v : R) : PowerSeries R :=
  X^2*(C v*((C v-1)-C v*X)*invLin v)

private theorem root_sum (v : R) : A v = plusRoot v + minusRoot v := by
  have h := inverse_eq v
  unfold A plusRoot minusRoot lin at *
  simp only [map_add, map_mul, map_ofNat, map_one]
  linear_combination (X^2*C v-X*C v+1) * h

private theorem root_mul (v : R) : -(plusRoot v * minusRoot v) = B v := by
  have h := inverse_eq v
  unfold B plusRoot minusRoot lin at *
  simp only [map_sub, map_mul, map_one]
  linear_combination (X^2*C v*(X+1)*(X*C v-C v+1)) * h

private theorem minus_vanish (v : R) {n : ℕ} (hn : 0 < n) :
    coeff n (jac v * minusRoot v ^ n) = 0 := by
  rw [minusRoot, mul_pow, ← pow_mul, mul_left_comm, coeff_X_pow_mul', if_neg (by omega)]


private lemma coeff_tpow (m k : ℕ) : coeff k ((1+X : PowerSeries R)^m) = (m.choose k : R) := by
  have h := Polynomial.coeff_one_add_X_pow R m k
  rw [← Polynomial.coeff_coe] at h
  simpa only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X] using h

private lemma lin_coeff (v : R) (m k : ℕ) :
    coeff k (lin v ^ m) = v^k * (m.choose k : R) := by
  have e : lin v = (rescale v) (1+X) := by simp [lin]
  rw [e, ← map_pow, coeff_rescale, coeff_tpow]

private def adjacent (m : ℕ) (v : R) : R :=
  ∑ j ∈ range (m+1), (m.choose j : R)*((m+1).choose (j+1):R)*v^j

private lemma diag (n : ℕ) (v : R) :
    coeff n (lin v^n * (1+X)^n) = rowJ n v := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, rowJ]
  refine sum_congr rfl fun j hj => ?_
  rw [lin_coeff, coeff_tpow, Nat.choose_symm (show j ≤ n from Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

private lemma subdiag (m : ℕ) (v : R) :
    coeff m (lin v^m * (1+X)^(m+1)) = adjacent m v := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, adjacent]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [lin_coeff, coeff_tpow, ← Nat.choose_symm (show m-j ≤ m+1 by omega),
    show m+1-(m-j)=j+1 by omega]
  ring

private lemma plus_coeff (m : ℕ) (v : R) :
    coeff (m+1) (jac v * plusRoot v^(m+1)) = rowJ (m+1) v + v*adjacent m v := by
  have h : jac v * lin v = lin v + C v * X := by
    rw [jac, sub_mul, inverse_eq, lin]; ring
  have e : jac v * plusRoot v^(m+1) = lin v^(m+1) * (1+X)^(m+1) +
      X*(C v*(lin v^m * (1+X)^(m+1))) := by
    unfold plusRoot
    rw [mul_pow, pow_succ (lin v)]
    linear_combination lin v^m * (1+X)^(m+1) * h
  rw [e, map_add, diag, coeff_succ_X_mul, coeff_C_mul, subdiag]

private lemma adjacent_relation (m : ℕ) (v : R) :
    2*(rowJ (m+1) v + v*adjacent m v) = 3*rowJ (m+1) v + (v-1)*rowJ m v := by
  have rowdiff : rowJ (m+1) v - rowJ m v =
      ∑ j ∈ range (m+1), (((m+1).choose (j+1) : R)^2-(m.choose (j+1):R)^2)*v^(j+1) := by
    have extend : rowJ m v = ∑ j ∈ range (m+1+1), (m.choose j : R)^2 * v^j := by
      rw [sum_range_succ]
      simp [rowJ]
    rw [extend, rowJ, sum_range_succ' _ (m+1), sum_range_succ' _ (m+1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, pow_zero, mul_one]
    rw [add_sub_add_right_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => (sub_mul _ _ _).symm
  have step : rowJ (m+1) v - rowJ m v + v * rowJ m v = 2*v*adjacent m v := by
    rw [rowdiff, rowJ, adjacent, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  linear_combination -step


private theorem sum_roots (n : ℕ) (hn : 0 < n) (v : R)
    (hLucas : ∀ x y : PowerSeries R, (∑ k ∈ range (n/2+1),
      (luc n k : PowerSeries R) * (x+y)^(n-2*k) * (-(x*y))^k) = x^n+y^n) :
    (∑ k ∈ range (n/2+1), (luc n k : R)*balancedWeight v (n-2*k) k) =
      coeff n (jac v * (plusRoot v)^n) := by
  have vanish := minus_vanish v hn
  rw [← add_zero (coeff n _), ← vanish, ← map_add, ← mul_add, ← hLucas, ← root_sum, root_mul]
  simp only [mul_sum, map_sum]
  refine sum_congr rfl fun k hk => ?_
  have bound := mem_range.mp hk
  rw [← balanced, show n-2*k+2*k=n by omega, ← coeff_C_mul, map_natCast]
  congr 1
  ring

/-- The quadratic whose power sum counts circular steps splits after the substitution
w=y²/(y+v). The negative root contributes zero to the constant term at infinity. -/
private theorem balanced_to_J_of_roots (n : ℕ) (hn : 0 < n) (v : R)
    (hLucas : ∀ x y : PowerSeries R, (∑ k ∈ range (n/2+1),
      (luc n k : PowerSeries R) * (x+y)^(n-2*k) * (-(x*y))^k) = x^n+y^n) :
    2 * (∑ k ∈ range (n/2+1), (luc n k : R)*balancedWeight v (n-2*k) k) =
      3*rowJ n v + (v-1)*rowJ (n-1) v := by
  rw [sum_roots n hn v hLucas]
  cases n with
  | zero => omega
  | succ m => rw [plus_coeff]; exact adjacent_relation m v

theorem balanced_sum_to_J (n : ℕ) (hn : 0 < n) (v : R) :
    2 * (∑ k ∈ range (n/2+1), (luc n k : R)*balancedWeight v (n-2*k) k) =
      3*rowJ n v + (v-1)*rowJ (n-1) v :=
  balanced_to_J_of_roots n hn v (lucas_roots n hn)

end P09.RowChange

namespace P09

/-- A weighted circular-step decomposition and an exact constant-term substitution give
the row polynomial as a linear combination of two binomial-square polynomials. -/
theorem rowR_eq_J {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (hn : 0 < n) (v : R) :
    2*(n:R)*rowR n v = 3*rowJ n v + (v-1)*rowJ (n-1) v := by
  rw [mul_assoc, rowR_eq_luc n hn v, RowChange.balanced_sum_to_J n hn v]

end P09
