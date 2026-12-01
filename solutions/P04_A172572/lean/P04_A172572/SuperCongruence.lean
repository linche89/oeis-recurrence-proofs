import P04_A172572.UnitParity
import P04_A172572.CarryRefinement
import P04_A172572.EdgeScaling
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.GCD.BigOperators

open Finset
namespace P04_A172572

private lemma common_order (p : ℕ) (hp : p.Prime) (b : Fin 15 → ℕ) (hne : ∃ e, b e ≠ 0) :
    ∃ s : ℕ, (∀ e, p ^ s ∣ b e) ∧ (∃ e, ¬ p ^ (s + 1) ∣ b e) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hex : ∃ s : ℕ, ∃ e, ¬ p ^ (s + 1) ∣ b e := by
    obtain ⟨e, he⟩ := hne
    refine ⟨padicValNat p (b e), e, ?_⟩
    rw [padicValNat_dvd_iff_le he]
    omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro e
  cases hs : Nat.find hex with
  | zero => simp
  | succ s =>
    by_contra h
    exact (Nat.find_min hex (m := s) (by omega)) ⟨e, h⟩

private lemma cancel_units (p z y u v m l k : ℕ) (hunit : p.Coprime v)
    (h : z * v = y * u) (hu : u ≡ v [MOD p ^ m]) (hy : p ^ l ∣ y) (hk : k ≤ l + m) :
    z ≡ y [MOD p ^ k] := by
  obtain ⟨c, hc⟩ := hy
  apply Nat.ModEq.cancel_left_of_coprime (hunit.pow_left k)
  rw [mul_comm v z, h, mul_comm v y, hc, mul_assoc, mul_assoc]
  apply Nat.ModEq.of_dvd (pow_dvd_pow p hk)
  rw [pow_add]
  exact (hu.mul_left c).mul_left' _

private lemma block_ratio (p s : ℕ) (b : Fin 15 → ℕ)
    (hdiv : ∀ e, p ^ s ∣ b e)
    (hblock : ∀ a, U p (p ^ (s + 1)*a) ≡ U p (p ^ (s + 1))^a [MOD (p ^ (s + 1))^2]) :
    U p (p * ∑ e, b e) ≡ (∏ e, U p (p * b e)) [MOD p ^ (2 * (s + 1))] := by
  choose c hc using hdiv
  have hscale (e : Fin 15) : p * b e = p ^ (s + 1) * c e := by rw [hc, pow_succ]; ring
  have hsum : p * ∑ e, b e = p ^ (s + 1) * ∑ e, c e := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun e _ => hscale e
  rw [show 2 * (s + 1) = (s + 1)*2 by omega, pow_mul, hsum]
  apply (hblock _).trans
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Nat.ModEq.prod fun e _ => by rw [hscale]; exact (hblock _).symm

/-- Scaling a degree vector by a prime preserves its multinomial weight modulo
the required prime power. The width-two unit block uses the parity of the first carry. -/
private lemma scaled_mult_modEq
    (p n t : ℕ) (hp : p.Prime) (hn : 0 < n) (b : Fin 15 → ℕ) (hd : ∀ v, deg b v = n * p ^ t) :
    mult (fun e => p * b e) ≡ mult b [MOD p ^ (2 * (t + 1))] := by
  have hpos := Nat.mul_pos hn (pow_pos hp.pos t)
  have hdivN : p ^ t ∣ n * p ^ t := dvd_mul_left _ _
  have hne : ∃ e, b e ≠ 0 := by
    by_contra! hzero
    apply Nat.ne_of_gt hpos
    rw [← hd 0]
    simp [deg, hzero]
  obtain ⟨s, hs, hmin⟩ := common_order p hp b hne
  have hunit : p.Coprime (∏ e, U p (p * b e)) :=
    Nat.Coprime.prod_right fun e _ => hp.coprime_iff_not_dvd.mpr (not_dvd_U hp _)
  let : Fact p.Prime := ⟨hp⟩
  have hv := val_bound p b _ t s hpos hd hdivN hmin
  have hval := (pow_dvd_pow p hv).trans pow_padicValNat_dvd
  by_cases hq : 2 < p ^ (s + 1)
  · apply cancel_units _ _ _ _ _ _ _ _ hunit (mult_unit_ratio hp b) (block_ratio p s b hs (fun a => unitBlock_congr p s a hp hq)) hval
    omega
  · have hple : p ≤ p ^ (s + 1) := Nat.le_self_pow (by omega) p
    have hp2 : p = 2 := by have := hp.two_le; omega
    subst p
    have hs0 : s = 0 := by
      by_contra hs'
      have h4 : 2^2 ≤ 2^(s + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    subst s
    simp only [Nat.sub_zero] at hval
    by_cases he : Even ((∑ e, b e) / 2 - ∑ e, b e / 2)
    · apply cancel_units 2 _ _ _ _ 2 (2 * t) _ hunit (mult_unit_ratio hp b) (unit_ratio_two_even b he) hval
      omega
    · have hodd := two_extra_carry b _ t hpos hd hdivN (by simpa using hmin) (Nat.not_even_iff_odd.mp he)
      have htwo : U 2 (2 * ∑ e, b e) ≡ (∏ e, U 2 (2 * b e)) [MOD 2] := by
        have hn1 := not_dvd_U hp (2 * ∑ e, b e)
        have hn2 := hp.coprime_iff_not_dvd.mp hunit
        simp only [Nat.dvd_iff_mod_eq_zero] at hn1 hn2
        exact (Nat.mod_two_ne_zero.mp hn1).trans (Nat.mod_two_ne_zero.mp hn2).symm
      apply cancel_units 2 _ _ _ _ 1 (2 * t + 1) _ hunit (mult_unit_ratio hp b) htwo
        ((pow_dvd_pow 2 hodd).trans pow_padicValNat_dvd)
      omega

/-- Bala's prime-power congruence for the edge-multiplicity sum. -/
theorem edgeSum_supercongruence (p n r : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ((p : ℤ) ^ (2 * r)) ∣ (edgeSum (n * p ^ r) : ℤ) - edgeSum (n * p ^ (r - 1)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h := edgeSum_scale p n t hp hn (scaled_mult_modEq p n t hp hn)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_pow, pow_succ p, mul_left_comm, mul_assoc,
    mul_comm] using Nat.modEq_iff_dvd.mp h.symm

/-- **Bala's conjecture (2)** for A172572: `a(n p^r) ≡ a(n p^(r-1)) (mod p^(2r))`. -/
theorem bala_two (p n r : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ((p : ℤ) ^ (2 * r)) ∣ (a (n * p ^ r) : ℤ) - a (n * p ^ (r - 1)) := by
  rw [a_eq_edgeSum, a_eq_edgeSum]
  exact edgeSum_supercongruence p n r hp hn hr

/-- **Bala's conjecture (1)** for A172572: `a(p) ≡ 90 (mod p²)`. -/
theorem bala_one (p : ℕ) (hp : p.Prime) : ((p : ℤ) ^ 2) ∣ (a p : ℤ) - 90 := by
  have h := bala_two p 1 1 hp le_rfl le_rfl
  simpa [a_1] using h

/-! ### Finite check through the (proved) recurrence -/

/-- Both congruences, checked for every instance with `n p^r ≤ 60`, on the sequence `aRec`
computed by the recurrence (`native_decide`). -/
theorem bala_checked_aRec :
    ∀ p ∈ range 61, ∀ n ∈ range 61, ∀ r ∈ range 7,
      (p.Prime ∧ 1 ≤ n ∧ 1 ≤ r ∧ n * p ^ r ≤ 60) →
        ((p : ℤ) ^ (2 * r)) ∣ aRec (n * p ^ r) - aRec (n * p ^ (r - 1)) := by
  native_decide

/-- The same finite check for `a` itself (uses `a_eq_aRec`, hence the bridge `a_eq_moment`). -/
theorem bala_checked (p n r : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (hr : 1 ≤ r) (hN : n * p ^ r ≤ 60) :
    ((p : ℤ) ^ (2 * r)) ∣ (a (n * p ^ r) : ℤ) - a (n * p ^ (r - 1)) := by
  have hp2 := hp.two_le
  have hn' : n < 61 := by
    have : n ≤ n * p ^ r := Nat.le_mul_of_pos_right n (pow_pos (by omega) r)
    omega
  have hpr : p ≤ p ^ r := Nat.le_self_pow (by omega) p
  have hp' : p < 61 := by
    have : p ^ r ≤ n * p ^ r := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hr' : r < 7 := by
    have h1 : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp2 r
    have h2 : p ^ r ≤ n * p ^ r := Nat.le_mul_of_pos_left _ (by omega)
    by_contra hc
    have hc : 7 ≤ r := not_lt.mp hc
    have : 2 ^ 7 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hc
    omega
  rw [a_eq_aRec, a_eq_aRec]
  exact bala_checked_aRec p (mem_range.mpr hp') n (mem_range.mpr hn') r (mem_range.mpr hr')
    ⟨hp, hn, hr, hN⟩

end P04_A172572
