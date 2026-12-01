import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Univariate Lagrange inversion for the weighted excursion series

The weight variables can lie in the coefficient ring. The proof of the coefficient
change of variables splits a formal series into its constant coefficient and its tail.
The positive-degree coefficient of the constant term contribution vanishes by the
formal derivative power rule.
-/

namespace P08
open PowerSeries

variable {R : Type*} [CommRing R] [IsAddTorsionFree R]

private lemma balance (G : R⟦X⟧) (n : ℕ) :
    coeff n (G ^ n * derivative R G) = coeff (n + 1) (G ^ (n + 1)) := by
  have h := coeff_derivative (G ^ (n + 1)) n
  rw [derivative_pow, Nat.add_sub_cancel] at h
  have hc : (↑(n + 1 : ℕ) : R⟦X⟧) = C (↑(n + 1 : ℕ) : R) := (map_natCast _ _).symm
  rw [hc, mul_assoc, coeff_C_mul] at h
  apply nsmul_right_injective (M := R) (Nat.succ_ne_zero n)
  simpa [nsmul_eq_mul, Nat.cast_add, mul_comm] using h

private noncomputable def jacobian (G A : R⟦X⟧) : R⟦X⟧ := 1 - X * (derivative R G * A)

private lemma jacobian_zero (G A : R⟦X⟧) (h : G * A = 1) (n : ℕ) :
    coeff (n + 1) (G ^ (n + 1) * jacobian G A) = 0 := by
  have e : G ^ (n + 1) * jacobian G A = G ^ (n + 1) - X * (G ^ n * derivative R G) := by
    unfold jacobian
    rw [pow_succ, mul_sub, mul_one]
    congr 1
    calc
      _ = X * (G ^ n * derivative R G) * (G * A) := by ring
      _ = _ := by rw [h, mul_one]
  rw [e, map_sub, coeff_succ_X_mul, balance, sub_self]

/-- Coefficient change of variables under x ↦ x A(x), where A G = 1.
The Jacobian makes this functional unchanged after removing the first coefficient. -/
private lemma change_variables (G A : R⟦X⟧) (h : G * A = 1) (f : R⟦X⟧) (n : ℕ) :
    coeff n (f.subst (X * A) * (G ^ n * jacobian G A)) = coeff n f := by
  have hz : (X * A).constantCoeff = 0 := by simp
  have hs : HasSubst (X * A) := HasSubst.of_constantCoeff_zero hz
  induction n generalizing f with
  | zero =>
    nth_rw 1 [eq_X_mul_shift_add_const f]
    rw [subst_add hs, subst_mul hs, subst_X hs, subst_C, pow_zero, one_mul]
    simp [coeff_zero_eq_constantCoeff, jacobian]
    exact constantCoeff_C _
  | succ n ih =>
    let tail : R⟦X⟧ := mk (fun j => coeff (j + 1) f)
    have hf : f = X * tail + C f.constantCoeff := eq_X_mul_shift_add_const f
    nth_rw 1 [hf]
    rw [subst_add hs, subst_mul hs, subst_X hs, subst_C, add_mul, map_add]
    change coeff (n + 1) (X * A * tail.subst (X * A) * (G ^ (n + 1) * jacobian G A)) +
      coeff (n + 1) (C f.constantCoeff * (G ^ (n + 1) * jacobian G A)) = _
    rw [coeff_C_mul, jacobian_zero G A h, mul_zero, add_zero]
    have he : X * A * tail.subst (X * A) * (G ^ (n + 1) * jacobian G A) =
        X * (tail.subst (X * A) * (G ^ n * jacobian G A)) := by
      rw [pow_succ]
      calc
        _ = (X * (tail.subst (X * A) * (G ^ n * jacobian G A))) * (G * A) := by ring
        _ = _ := by rw [h, mul_one]
    rw [he, coeff_succ_X_mul, ih]
    exact coeff_mk ..

/-- Lagrange inversion for the reverse of x/G(x), in its division-free form. -/
theorem lagrange_of_reversion (G A U : R⟦X⟧) (h : G * A = 1)
    (hu : U.subst (X * A) = X) (n : ℕ) :
    (n + 1 : R) * coeff (n + 1) U = coeff n (G ^ (n + 1)) := by
  have e := change_variables G A h U (n + 1)
  rw [hu, coeff_succ_X_mul] at e
  cases n with
  | zero => simpa [jacobian, coeff_zero_eq_constantCoeff] using e.symm
  | succ n =>
    have hJ : G ^ (n + 1 + 1) * jacobian G A = G ^ (n + 1 + 1) - X * (G ^ (n + 1) * derivative R G) := by
      unfold jacobian
      rw [pow_succ G (n + 1), mul_sub, mul_one]
      congr 1
      calc
        _ = X * (G ^ (n + 1) * derivative R G)*(G * A) := by ring
        _ = _ := by rw [h, mul_one]
    rw [hJ, map_sub, coeff_succ_X_mul] at e
    have hd := coeff_derivative (G ^ (n + 1 + 1)) n
    rw [derivative_pow, Nat.add_sub_cancel] at hd
    have hc : (↑(n + 1 + 1 : ℕ) : R⟦X⟧) = C (↑(n + 1 + 1 : ℕ) : R) := (map_natCast _ _).symm
    rw [hc, mul_assoc, coeff_C_mul] at hd
    push_cast at *
    linear_combination -(n + 1 + 1 : R)*e - hd


/-- Univariate Lagrange inversion for U = X G(U), with G(0) = 1. -/
theorem lagrange_coeff (G U : R⟦X⟧) (hG : G.constantCoeff = 1)
    (hU : U = X * G.subst U) (n : ℕ) :
    (n + 1 : R) * coeff (n + 1) U = coeff n (G ^ (n + 1)) := by
  let A := invOfUnit G 1
  have h : G * A = 1 := mul_invOfUnit G 1 (by simpa using hG)
  have ha : A.constantCoeff = 1 := by
    have e := congrArg (constantCoeff (R := R)) h
    simpa [hG] using e
  let g := X * A
  have hg0 : g.constantCoeff = 0 := by simp [g]
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero hg0
  have hu0 : U.constantCoeff = 0 := by nth_rw 1 [hU]; simp
  have hus : HasSubst U := HasSubst.of_constantCoeff_zero hu0
  have hgu : g.subst U = X := by
    change (X * A).subst U = X
    rw [subst_mul hus, subst_X hus]
    calc
      U * A.subst U = X * (G.subst U * A.subst U) := by nth_rw 1 [hU]; ring
      _ = X := by rw [← subst_mul hus, h, ← coe_substAlgHom hus, map_one, mul_one]
  have hu1 : IsUnit (coeff 1 g) := by
    change IsUnit (coeff (0+1) (X * A))
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, ha]
    exact isUnit_one
  let Q := g.substInvOfIsUnit hu1
  have hQ : Q.subst g = X := subst_substInvOfIsUnit_left g hg0 hu1
  have hQU : U = Q := by
    calc U = subst U X := (subst_X hus).symm
         _ = subst U (Q.subst g) := by rw [hQ]
         _ = Q := by rw [subst_comp_subst_apply hs hus, hgu]; simp
  apply lagrange_of_reversion G A U h
  rw [hQU]
  exact hQ


/-- Lagrange--Bürmann with a test series. All differentiation and coefficient
identities are formal over the coefficient ring. -/
theorem burmann_of_reversion (G A U H : R⟦X⟧) (h : G*A=1)
    (u0 : U.constantCoeff=0) (hu : U.subst (X*A) = X) (n : ℕ) :
    (n+1 : R) * coeff (n+1) (H.subst U) = coeff n (derivative R H * G^(n+1)) := by
  have hx0 : (X*A).constantCoeff = 0 := by simp
  have hs : HasSubst (X*A) := HasSubst.of_constantCoeff_zero hx0
  have he := change_variables G A h (H.subst U) (n+1)
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero u0) hs, hu] at he
  rw [X_subst] at he
  have hj : H * (G^(n+1) * jacobian G A) =
      H*G^(n+1) - X*(H*G^n*derivative R G) := by
    rw [jacobian, mul_sub, mul_one, mul_sub]
    congr 1
    calc
      _ = (X*(H*G^n*derivative R G)) * (G*A) := by rw [pow_succ]; ring
      _ = _ := by rw [h, mul_one]
  rw [hj, map_sub, coeff_succ_X_mul] at he
  have hd := coeff_derivative (H*G^(n+1)) n
  have d : derivative R (H*G^(n+1)) =
      derivative R H*G^(n+1) + C ((n+1 : ℕ) : R)*(H*G^n*derivative R G) := by
    rw [Derivation.leibniz, derivative_pow, Nat.add_sub_cancel, map_natCast]
    simp only [smul_eq_mul]
    ring
  rw [d, map_add, coeff_C_mul] at hd
  push_cast at hd
  linear_combination -(n+1:R)*he - hd

/-- If the constant coefficient of G is invertible, the fixed point U=X G(U)
satisfies the usual Lagrange--Bürmann coefficient formula for every H. -/
theorem burmann_coeff_unit (G U H : R⟦X⟧) (u : Rˣ) (hg : G.constantCoeff = u)
    (hU : U = X * G.subst U) (n : ℕ) :
    (n+1 : R) * coeff (n+1) (H.subst U) = coeff n (derivative R H * G^(n+1)) := by
  let A := invOfUnit G u
  have h : G*A=1 := mul_invOfUnit G u hg
  have ha : A.constantCoeff = (u⁻¹:Rˣ) := by simp [A]
  let g := X*A
  have hg0 : g.constantCoeff=0 := by simp [g]
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero hg0
  have hu0 : U.constantCoeff=0 := by nth_rw 1 [hU]; simp
  have hus : HasSubst U := HasSubst.of_constantCoeff_zero hu0
  have hgu : g.subst U = X := by
    change (X*A).subst U = X
    rw [subst_mul hus, subst_X hus]
    calc
      U*A.subst U = X*(G.subst U * A.subst U) := by nth_rw 1 [hU]; ring
      _ = X := by rw [← subst_mul hus, h, ← coe_substAlgHom hus, map_one, mul_one]
  have hlin : IsUnit (coeff 1 g) := by
    change IsUnit (coeff (0+1) (X*A))
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, ha]
    exact Units.isUnit _
  let Q := g.substInvOfIsUnit hlin
  have hQ : Q.subst g = X := subst_substInvOfIsUnit_left g hg0 hlin
  have hUQ : U=Q := by
    calc U = subst U X := (subst_X hus).symm
         _ = subst U (Q.subst g) := by rw [hQ]
         _ = Q := by rw [subst_comp_subst_apply hs hus, hgu]; simp
  exact burmann_of_reversion G A U H h hu0 (hUQ ▸ hQ) n

end P08
