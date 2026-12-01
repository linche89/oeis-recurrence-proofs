import P04_A172572.EdgeCounts

namespace P04_A172572
open Finset

/-- An odd first binary carry improves the multinomial valuation by one,
including when the regular degree is odd and t = 0. -/
theorem two_extra_carry (b : Fin 15 → ℕ) (N t : ℕ) (hN : 0 < N)
    (hdeg : ∀ v, deg b v = N) (ht : 2 ^ t ∣ N) (hs : ∃ e, ¬ 2 ∣ b e)
    (hodd : Odd ((∑ e, b e) / 2 - ∑ e, b e / 2)) :
    2*t+1 ≤ padicValNat 2 (mult b) := by
  let K := ∑ e, b e
  have hK3 : K = 3 * N := sum_eq_three_mul b N hdeg
  have hKpos : 0 < K := by omega
  let B := Nat.log 2 K + 2
  have hlog : Nat.log 2 K < B := by simp [B]
  have hB : 1 < B := by simp [B]
  have htB : t < B := by
    have hpt : 2 ^ t ≤ K := Nat.le_of_dvd hKpos
      (dvd_trans ht (by rw [hK3]; exact dvd_mul_left N 3))
    exact lt_of_le_of_lt (Nat.le_log_of_pow_le (by decide) hpt) hlog
  have hle : ∀ e, b e ≤ K := fun e =>
    single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ e)
  have hfac : ∀ e, padicValNat 2 (b e).factorial = ∑ i ∈ Ico 1 B, b e / 2^i := by
    intro e
    exact padicValNat_factorial ((Nat.log_mono_right (hle e)).trans_lt hlog)
  have hv : (∑ i ∈ Ico 1 B, K / 2^i) =
      (∑ i ∈ Ico 1 B, ∑ e, b e / 2^i) + padicValNat 2 (mult b) := by
    rw [← padicValNat_factorial hlog, sum_comm, ← funext hfac,
      ← padicValNat_prod_factorial, ← padicValNat.mul _ _, mult_spec]
    · exact prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
    · exact (Nat.multinomial_pos univ b).ne'
  have hlevels (i : ℕ) (hi : i ∈ Ico 1 B) (hit : i ≤ t) :
      (∑ e, b e / 2^i) + 2 ≤ K / 2^i := by
    obtain ⟨e, he⟩ := hs
    apply carry_ge_two b N (2^i) (by positivity) hdeg (dvd_trans (pow_dvd_pow 2 hit) ht)
    exact ⟨e, fun he' => he (dvd_trans (dvd_pow_self 2 (by have := (mem_Ico.mp hi).1; omega)) he')⟩
  have hterm (i : ℕ) (hi : i ∈ Ico 1 B) :
      (∑ e, b e / 2^i) + (if i ≤ t then 2 else 0) + (if i = 1 then 1 else 0) ≤ K / 2^i := by
    by_cases he : i = 1
    · subst i
      rcases hodd with ⟨z, hz⟩
      change K / 2 - _ = _ at hz
      by_cases ht1 : 1 ≤ t
      · have h := hlevels 1 hi ht1
        simp only [pow_one] at h
        simp [ht1]; omega
      · have h := sum_div_le b 2
        change _ ≤ K / 2 at h
        simp [ht1]; omega
    · by_cases hit : i ≤ t
      · simpa [hit, he] using hlevels i hi hit
      · simpa [hit, he] using sum_div_le b (2^i)
  have hcount : (∑ i ∈ Ico 1 B, if i ≤ t then 2 else 0) = 2*t := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    have heq : (Ico 1 B).filter (· ≤ t) = Ico 1 (t+1) := by
      ext i; simp only [mem_filter, mem_Ico]; omega
    rw [heq, Nat.card_Ico]; omega
  have hfirst : (∑ i ∈ Ico 1 B, if i = 1 then 1 else 0) = 1 := by simp [hB]
  have hsum := sum_le_sum hterm
  simp only [sum_add_distrib, hcount, hfirst] at hsum
  omega

end P04_A172572
