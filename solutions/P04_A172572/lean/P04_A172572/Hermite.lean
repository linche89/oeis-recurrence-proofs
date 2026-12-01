import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
open Polynomial

/-!
# Gaussian functional, Hermite-type polynomials and the integration-by-parts relation

Everything here is purely algebraic: `L` is the linear functional on `ℚ[X]` with
`L(X^k) = E[Z^k]` (Gaussian moments), and `L_ibp` is Gaussian integration by parts
`L(X f) = L(f')`, proved for all polynomials.
-/

namespace P04_A172572

/-- Gaussian moments `E[Z^k]`: 1, 0, (k-1)!! -/
def gm : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | (k+2) => (k+1) * gm k

noncomputable def L : ℚ[X] →ₗ[ℚ] ℚ := Polynomial.lsum (fun k => gm k • LinearMap.id)

lemma L_monomial (k : ℕ) (c : ℚ) : L (monomial k c) = gm k * c := by
  simp [L, Polynomial.lsum_apply]

theorem L_ibp (f : ℚ[X]) : L (X * f) = L (derivative f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, map_add, hp, hq]
  | monomial k c =>
    rw [X_mul_monomial, derivative_monomial, L_monomial, L_monomial]
    cases k with
    | zero => simp [gm]
    | succ j => simp [gm]; ring

lemma L_C_mul (a : ℚ) (p : ℚ[X]) : L (C a * p) = a * L p := by
  rw [C_mul', map_smul, smul_eq_mul]

variable (ε : ℚ)
noncomputable def Q : ℕ → ℚ[X]
  | 0 => 1
  | 1 => X
  | (n+2) => X * Q (n+1) + C (ε * (n+1)) * Q n

lemma Q_succ_succ (n : ℕ) : Q ε (n+2) = X * Q ε (n+1) + C (ε * ((n:ℚ)+1)) * Q ε n := rfl

lemma Q_deriv_aux (n : ℕ) : derivative (Q ε (n+1)) = C ((n:ℚ)+1) * Q ε n ∧
    derivative (Q ε (n+2)) = C ((n:ℚ)+2) * Q ε (n+1) := by
  induction n with
  | zero =>
    refine ⟨by simp [Q], ?_⟩
    rw [Q_succ_succ]
    simp [Q, map_ofNat]; ring
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [ih.2]; push_cast; ring_nf
    · have h3 : Q ε (n+1+2) = X * Q ε (n+2) + C (ε * ((n:ℚ)+2)) * Q ε (n+1) := by
        rw [Q_succ_succ]; push_cast; ring_nf
      rw [h3, derivative_add, derivative_mul, derivative_mul, derivative_X, derivative_C, ih.2, ih.1,
        Q_succ_succ ε n]
      simp only [map_add, map_mul, map_natCast, C_1, map_ofNat]
      push_cast; ring


lemma Q_deriv (n : ℕ) : derivative (Q ε (n+1)) = C ((n:ℚ)+1) * Q ε n := (Q_deriv_aux ε n).1

lemma Q_deriv_low (hε : ε * ε = 1) (m : ℕ) :
    derivative (Q ε m) = C ε * (Q ε (m+1) - X * Q ε m) := by
  cases m with
  | zero => simp [Q]
  | succ j =>
    rw [Q_deriv, Q_succ_succ]
    have : C ε * C (ε * ((j:ℚ)+1)) = C ((j:ℚ)+1) := by
      rw [← C_mul, ← mul_assoc, hε, one_mul]
    rw [← this]; ring

/-- mixed moments `M_{r,a,b}(m) = L(x^r Q_{m+1}^a Q_m^b)` -/
noncomputable def mom (m r a b : ℕ) : ℚ := L (X^r * Q ε (m+1)^a * Q ε m^b)

lemma deriv_pow' (p : ℚ[X]) (k : ℕ) : derivative (p^k) = C (k:ℚ) * p^(k-1) * derivative p := by
  rw [derivative_pow]

theorem rel (hε : ε * ε = 1) (m r a b : ℕ) :
    (1 + ε * b) * mom ε m (r+1) a b = r * mom ε m (r-1) a b
      + a * ((m:ℚ)+1) * mom ε m r (a-1) (b+1) + ε * b * mom ε m r (a+1) (b-1) := by
  set y := Q ε (m+1) with hy
  set z := Q ε m with hz
  have key : L (X * (X^r * y^a * z^b)) = L (derivative (X^r * y^a * z^b)) := L_ibp _
  have dy : derivative y = C ((m:ℚ)+1) * z := Q_deriv ε m
  have dz : derivative z = C ε * (y - X * z) := Q_deriv_low ε hε m
  have e1 : X * (X^r * y^a * z^b) = X^(r+1) * y^a * z^b := by ring
  have hd : derivative (X^r * y^a * z^b) = C (r:ℚ) * (X^(r-1) * y^a * z^b)
      + C ((a:ℚ) * ((m:ℚ)+1)) * (X^r * y^(a-1) * z^(b+1))
      + C (ε * b) * (X^r * y^(a+1) * z^(b-1)) - C (ε * b) * (X^(r+1) * y^a * z^b) := by
    rw [derivative_mul, derivative_mul, derivative_X_pow, derivative_pow, derivative_pow, dy, dz]
    cases b with
    | zero => simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, sub_zero, add_zero, C_mul]; ring
    | succ b' => simp only [Nat.add_sub_cancel, C_mul]; ring
  rw [e1, hd] at key
  simp only [map_add, map_sub, L_C_mul] at key
  unfold mom
  rw [← hy, ← hz]
  linear_combination key

/-- the sign for A172572 (`exp(xt - t^2/2)`, probabilists' Hermite polynomials) -/
def eps : ℚ := -1

lemma eps_sq : eps * eps = 1 := by norm_num [eps]

end P04_A172572
