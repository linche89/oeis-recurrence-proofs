import P08_A215570.Lagrange
import Mathlib

namespace P09
open PowerSeries

/-- A solution of U=tG(U) over a rational domain, with its full coefficient formula.
The solution descends from the fraction field via the explicit coefficient of U. -/
theorem exists_burmann {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] [CharZero R] (G : R⟦X⟧) :
    ∃ U : R⟦X⟧, U.constantCoeff = 0 ∧ U = X*G.subst U ∧ ∀ (H : R⟦X⟧) (n : ℕ),
      (n+1:R)*coeff (n+1) (H.subst U) = coeff n (derivative R H * G^(n+1)) := by
  by_cases hg : G.constantCoeff = 0
  · refine ⟨0, by simp, by rw [subst_zero_of_constantCoeff_zero hg, mul_zero], ?_⟩
    intro H n
    obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hg
    have e : H.subst (0:R⟦X⟧) = C H.constantCoeff := by
      simp [subst_zero_eq_C_constantCoeff, Algebra.algebraMap_self]; rfl
    rw [e, coeff_C, if_neg (by omega), mul_zero, mul_pow, mul_left_comm, coeff_X_pow_mul',
      if_neg (by omega)]
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  let _ : CharZero K := ⟨fun a b hab => Nat.cast_injective (R := R) (hinj
    (by simpa only [map_natCast] using hab : ι (a:R) = ι (b:R)))⟩
  let G' := G.map ι
  have hnz : G'.constantCoeff ≠ 0 := by
    change constantCoeff (G.map ι) ≠ 0
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    exact (map_ne_zero_iff ι hinj).2 hg
  let A := G'⁻¹
  have hA : G'*A = 1 := PowerSeries.mul_inv_cancel G' hnz
  let g := X*A
  have g0 : g.constantCoeff=0 := by simp [g]
  have lin : IsUnit (coeff 1 g) := by
    change IsUnit (coeff (0+1) (X*A))
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
    have h := congrArg (constantCoeff (R := K)) hA
    rw [map_mul, map_one] at h
    exact isUnit_iff_ne_zero.mpr (fun hz => by rw [hz,mul_zero] at h; exact zero_ne_one h)
  let V := g.substInvOfIsUnit lin
  have hv0 : V.constantCoeff=0 := constantCoeff_substInvOfIsUnit g lin
  have hv : V.subst g = X := subst_substInvOfIsUnit_left g g0 lin
  have hgv : g.subst V = X := subst_substInvOfIsUnit_right g g0 lin
  have hsv : HasSubst V := HasSubst.of_constantCoeff_zero hv0
  have fixed : V = X*G'.subst V := by
    rw [← hgv, show g=X*A by rfl, subst_mul hsv, subst_X hsv, mul_assoc, ← subst_mul hsv,
      mul_comm A, hA, ← coe_substAlgHom hsv, map_one, mul_one]
  let U : R⟦X⟧ := mk fun k => match k with
    | 0 => 0
    | n+1 => algebraMap ℚ R ((n+1 : ℚ)⁻¹) * coeff n (G^(n+1))
  have hu0 : U.constantCoeff=0 := by simp [U, ← coeff_zero_eq_constantCoeff_apply]
  have hus : HasSubst U := HasSubst.of_constantCoeff_zero hu0
  have hu (n : ℕ) : (n+1:R)*coeff (n+1) U = coeff n (G^(n+1)) := by
    simp only [U, coeff_mk]
    have h := congrArg (algebraMap ℚ R) (mul_inv_cancel₀ (by positivity : (n+1:ℚ) ≠ 0))
    simp only [← mul_assoc,
      show (↑n + 1 : R) * (algebraMap ℚ R) ((n+1:ℚ)⁻¹) = 1 from
        (by simpa only [map_mul, map_add, map_natCast, map_one] using h), one_mul]
  have matchU : U.map ι = V := by
    ext n
    cases n with
    | zero => rw [coeff_map, coeff_zero_eq_constantCoeff_apply, hu0, map_zero,
        coeff_zero_eq_constantCoeff_apply, hv0]
    | succ n =>
      rw [coeff_map]
      apply mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n : (n+1:K) ≠ 0)
      have hu' := congrArg ι (hu n)
      have rg : ι (coeff n (G^(n+1))) = coeff n (G'^(n+1)) := by
        change _ = coeff n ((PowerSeries.map ι G)^(n+1))
        rw [← map_pow (PowerSeries.map ι), coeff_map]
      rw [map_mul, map_add, map_natCast, map_one, rg] at hu'
      exact hu'.trans (P08.lagrange_of_reversion G' A V hA hv n).symm
  have lift (f : R⟦X⟧) : PowerSeries.map ι (f.subst U) = (PowerSeries.map ι f).subst V := by
    rw [← matchU]
    exact PowerSeries.map_subst (h := ι) hus f
  refine ⟨U, hu0, ?_, ?_⟩
  · apply PowerSeries.map_injective ι hinj
    rw [map_mul, map_X, lift, matchU]
    exact fixed
  · intro H n
    apply hinj
    have hd : (derivative R H).map ι = derivative K (H.map ι) := by
      ext k
      rw [coeff_map, coeff_derivative, coeff_derivative, coeff_map, map_mul, map_add, map_natCast, map_one]
    have lhs : ι (coeff (n+1) (H.subst U)) = coeff (n+1) ((H.map ι).subst V) := by
      rw [← lift, coeff_map]
    have rhs : ι (coeff n (derivative R H * G^(n+1))) = coeff n (derivative K (H.map ι) * G'^(n+1)) := by
      rw [← hd]
      change _ = coeff n (PowerSeries.map ι _ * (PowerSeries.map ι G)^(n+1))
      rw [← map_pow (PowerSeries.map ι), ← map_mul (PowerSeries.map ι), coeff_map]
    rw [map_mul, map_add, map_natCast, map_one, lhs, rhs]
    exact P08.burmann_of_reversion G' A V _ hA hv0 hv n

end P09
