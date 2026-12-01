import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Euler's transformation for the two series with upper parameters (−n,−n)
and (n+1,n+1). Their coefficient recurrences determine the solutions of the
formal hypergeometric differential equation with constant coefficient one. -/
namespace P09

open PowerSeries Finset

noncomputable section

private abbrev deriv (F : PowerSeries ℚ) := derivative ℚ F
private def theta (F : PowerSeries ℚ) := X * deriv F

private theorem coeff_theta (k : ℕ) (F : PowerSeries ℚ) :
    coeff k (theta F) = k * coeff k F := by
  cases k with
  | zero => simp [theta]
  | succ j => simp [theta, coeff_derivative, mul_comm]

private def gauss (s : ℚ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  X*(1-X)*deriv (deriv F) + (1-(1+2*C s)*X)*deriv F - (C s)^2*F

private theorem coeff_gauss (s : ℚ) (F : PowerSeries ℚ) (k : ℕ) :
    coeff k (gauss s F) = ((k:ℚ)+1)^2 * coeff (k+1) F - ((k:ℚ)+s)^2 * coeff k F := by
  have eq : gauss s F = deriv (theta F) - (theta (theta F) +
      C (2*s) * theta F + C (s^2)*F) := by
    unfold theta gauss deriv
    rw [Derivation.leibniz]
    simp only [PowerSeries.derivative_X, smul_eq_mul, mul_one, map_pow, map_mul, map_ofNat]
    ring
  rw [eq, map_sub, map_add, map_add, coeff_derivative, coeff_theta, coeff_theta,
    coeff_C_mul, coeff_C_mul, coeff_theta]
  push_cast
  ring

private theorem gauss_unique {s : ℚ} {F G : PowerSeries ℚ} (hf : gauss s F = 0)
    (hg : gauss s G = 0) (h0 : coeff 0 F = coeff 0 G) : F = G := by
  ext k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have h1 := coeff_gauss s F k
    have h2 := coeff_gauss s G k
    rw [hf, map_zero, ih] at h1
    rw [hg, map_zero] at h2
    have e : ((k:ℚ)+1)^2 * coeff (k+1) F = ((k:ℚ)+1)^2 * coeff (k+1) G := by linarith
    exact mul_left_cancel₀ (by positivity) e

private def w : PowerSeries ℚ := 1-X

private theorem deriv_w_pow (d : ℕ) :
    w * deriv (w^d) = -C (d : ℚ) * w^d := by
  have hw : deriv w = -1 := by simp [deriv, w]
  cases d with
  | zero => simp [deriv]
  | succ d =>
    change w * (derivative ℚ) (w ^ (d+1)) = _
    rw [PowerSeries.derivative_pow, show (derivative ℚ) w = -1 from hw, pow_succ w d]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
    ring

private theorem deriv2_w_pow (d : ℕ) :
    w^2 * deriv (deriv (w^d)) = C ((d:ℚ)*((d:ℚ)-1)) * w^d := by
  have h := congrArg (derivative ℚ) (deriv_w_pow d)
  have hw : deriv w = -1 := by simp [deriv,w]
  simp only [Derivation.leibniz, smul_eq_mul, map_neg, PowerSeries.derivative_C, neg_zero,
    mul_zero, add_zero] at h
  change w*deriv (deriv (w^d)) + _ * deriv w = _ at h
  rw [hw] at h
  simp only [map_mul, map_sub, map_one]
  linear_combination w*h - (C (d:ℚ) - 1)*deriv_w_pow d

private theorem euler_conjugate (n : ℕ) (F : PowerSeries ℚ) (hg : gauss ((n:ℚ)+1) F = 0) :
    gauss (-(n:ℚ)) (w^(2*n+1)*F) = 0 := by
  let V := w^(2*n+1)
  have h1 : w*deriv V = -(2*C (n:ℚ)+1)*V := by
    simpa [V, Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_ofNat] using deriv_w_pow (2*n+1)
  have h2 : w^2*deriv (deriv V) = (2*C (n:ℚ)+1)*(2*C (n:ℚ))*V := by
    simpa [V, Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_ofNat] using deriv2_w_pow (2*n+1)
  have rel : ∀ A B : PowerSeries ℚ, deriv (A*B) = A*deriv B+B*deriv A := by
    intro A B; exact (derivative ℚ).leibniz A B
  have e : w^2 * gauss (-(n:ℚ)) (V*F) = w^2 * V * gauss ((n:ℚ)+1) F := by
    simp only [gauss, rel, show ∀ A B : PowerSeries ℚ, deriv (A+B) = deriv A+deriv B from
      fun A B => map_add _ _ _, map_neg, map_add, map_one]
    -- Multiply through by (1−X)^2 before using the derivatives of the prefactor.
    linear_combination (norm := (dsimp [w] at *; ring)) (X*w*F) * h2 +
      (2*X*w^2*deriv F + (1-(1-2*C (n:ℚ))*X)*w*F) * h1
  rw [hg, mul_zero] at e
  have hw : w ≠ 0 := by
    intro h
    have e := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
    simpa [w] using e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hw)

/-- The terminating binomial-square series. -/
noncomputable def Jseries (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (n.choose k : ℚ)^2

/-- The binomial-square series after Euler's transformation. -/
noncomputable def risingSeries (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => ((n+k).choose k : ℚ)^2

theorem euler_binomial_square (n : ℕ) :
    Jseries n = (1-X)^(2*n+1) * risingSeries n := by
  apply gauss_unique (s := -(n:ℚ))
  · ext k
    rw [coeff_gauss]
    simp only [Jseries, coeff_mk, map_zero]
    have hc : ((k:ℚ)+1) * n.choose (k+1) = ((n:ℚ)-k)*n.choose k := by
      by_cases hk : k ≤ n
      · have h := Nat.choose_succ_right_eq n k
        have e : (n.choose (k+1) : ℚ)*((k:ℚ)+1) = (n.choose k : ℚ)*(n-k : ℕ) := by exact_mod_cast h
        rw [Nat.cast_sub hk] at e
        linear_combination e
      · simp [Nat.choose_eq_zero_of_lt (by omega : n < k),
            Nat.choose_eq_zero_of_lt (by omega : n < k+1)]
    linear_combination (norm := ring) (((k:ℚ)+1)*n.choose (k+1)+((n:ℚ)-k)*n.choose k)*hc
  · apply euler_conjugate
    ext k
    rw [coeff_gauss]
    simp only [risingSeries, coeff_mk, map_zero]
    have hc := Nat.add_one_mul_choose_eq (n+k) k
    have h : ((n:ℚ)+k+1)*((n+k).choose k : ℚ) =
        ((n+(k+1)).choose (k+1) : ℚ)*((k:ℚ)+1) := by exact_mod_cast hc
    linear_combination -(((k:ℚ)+1)*(n+(k+1)).choose (k+1)+((n:ℚ)+k+1)*(n+k).choose k)*h
  · simp [Jseries, risingSeries, coeff_zero_eq_constantCoeff_apply]

end
end P09
