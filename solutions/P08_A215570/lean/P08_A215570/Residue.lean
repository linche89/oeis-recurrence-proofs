import P08_A215570.Defs
import Mathlib.RingTheory.PowerSeries.Derivative

/-! Taylor coefficients at t = 1 of the monomial residues in the Legendre
calculation. Integration by parts here is the coefficient rule for the formal
derivative over ℚ. -/

namespace P08

open PowerSeries Finset

private noncomputable abbrev t : PowerSeries ℚ := 1 + X
private noncomputable abbrev d : PowerSeries ℚ := (2 + X)⁻¹

private lemma const_two : constantCoeff (2 : PowerSeries ℚ) = (2 : ℚ) :=
  map_ofNat (constantCoeff : PowerSeries ℚ →+* ℚ) 2

private lemma denom_cancel : (2 + X : PowerSeries ℚ) * d = 1 := by
  apply PowerSeries.mul_inv_cancel
  norm_num [const_two]

private lemma deriv_t : derivative ℚ t = 1 := by simp [t]
private lemma deriv_d : derivative ℚ d = -d^2 := by
  rw [d, PowerSeries.derivative_inv']
  simp [show (2 : PowerSeries ℚ) = 1+1 by norm_num]

private noncomputable def res (m k : ℕ) : ℚ := coeff k (t^m * d^(k+1))

private lemma res_step (m k : ℕ) :
    2*((k:ℚ)+1)*res m (k+1) = ((m:ℚ)-1-2*k) * res m k := by
  let F := t^m * d^(k+1)
  let A := t^m * d^(k+2)
  let G := t^(m+1) * d^(k+1)
  have base : F = (2+X) * A := by
    dsimp [F,A]
    rw [pow_succ d (k+1)]
    linear_combination -(t^m * d^(k+1))*denom_cancel
  have dg : derivative ℚ G = C ((m:ℚ)+1) * F - C ((k:ℚ)+1) * (t*A) := by
    dsimp [G,F,A]
    rw [Derivation.leibniz, PowerSeries.derivative_pow, PowerSeries.derivative_pow,
      deriv_t, deriv_d]
    simp only [Nat.add_sub_cancel, smul_eq_mul, Nat.cast_add, Nat.cast_one,
      map_add, map_natCast, map_one]
    rw [pow_succ t m, pow_succ d (k+1), pow_succ d k]
    ring
  have hg : G + X * (t*A) = 2 * (A + X * F) := by
    change t ^ (m+1) * d ^ (k+1) + _ = _
    have ht : t ^ (m+1) * d^(k+1) = F*t := by dsimp [F]; rw [pow_succ]; ring
    rw [ht]
    rw [base]
    change (2+X)*A*(1+X) + X*((1+X)*A) = _
    ring
  have ed := congrArg (coeff k) dg
  rw [coeff_derivative, map_sub, coeff_C_mul, coeff_C_mul] at ed
  have eg := congrArg (coeff (k+1)) hg
  rw [two_mul] at eg
  simp only [map_add, coeff_succ_X_mul] at eg
  change 2*((k:ℚ)+1)*coeff (k+1) A = ((m:ℚ)-1-2*k)*coeff k F
  linear_combination ((k:ℚ)+1) * -eg + ed

/-- At t=1, the residue of t^m/(t²−1)^(k+1) dt is half a generalized binomial. -/
theorem residue_at_one (m k : ℕ) :
    coeff k ((1 + X : PowerSeries ℚ)^m * ((2 + X : PowerSeries ℚ)⁻¹)^(k+1)) =
      (1/2 : ℚ) * gbin (((m:ℚ)-1)/2) k := by
  change res m k = _
  induction k with
  | zero =>
    simp [res, t, d, coeff_zero_eq_constantCoeff_apply, gbin]
    norm_num [const_two]
  | succ k ih =>
    have hr := res_step m k
    rw [ih] at hr
    have hk : ((k:ℚ)+1) ≠ 0 := by positivity
    have fac : (k.factorial : ℚ) ≠ 0 := by positivity
    unfold gbin at hr ⊢
    rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp at hr ⊢
    linear_combination hr

end P08
