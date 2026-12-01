import P09_A215562.Row

namespace P09
open Finset
variable {R : Type*} [CommRing R]

private lemma luc_pascal (n k : ℕ) (hn : 2*k < n) :
    luc (n+2) (k+1) = luc (n+1) (k+1) + luc n k := by
  have hL : n+2-(k+1) = (n-k)+1 := by omega
  have hR : n+1-(k+1) = n-k := by omega
  by_cases hk : k=0
  · subst k
    simp [luc, Nat.choose_one_right]
  · have p := Nat.choose_succ_succ (n-k-1) (k-1)
    have q := Nat.choose_succ_succ (n-k) k
    simp only [Nat.succ_eq_add_one] at p q
    rw [show n-k-1+1 = n-k by omega, show k-1+1=k by omega] at p
    simp only [luc, hL, hR, Nat.succ_ne_zero, hk, if_false, Nat.add_sub_cancel]
    omega

private lemma luc_even (k : ℕ) (hk : 0 < k) : luc (2*k) k = 2 := by
  simp [luc, show 2*k-k=k by omega, hk.ne']

private def lucTerm (a b : R) (n k : ℕ) : R :=
  if 2*k ≤ n then (luc n k : R)*a^(n-2*k)*b^k else 0

private theorem term_step (a b : R) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    lucTerm a b (n+2) (k+1) = a*lucTerm a b (n+1) (k+1) + b*lucTerm a b n k := by
  rcases lt_trichotomy (2*k) n with h|h|h
  · have ha : n+2-2*(k+1) = n-2*k := by omega
    have hb : n+1-2*(k+1)+1 = n-2*k := by omega
    simp only [lucTerm, if_pos (by omega : 2*(k+1) ≤ n+2),
      if_pos (by omega : 2*(k+1) ≤ n+1), if_pos h.le, ha, luc_pascal n k h, Nat.cast_add]
    rw [← hb, pow_succ a, pow_succ b]
    ring
  · subst n
    have hk : 0 < k := by omega
    have h2 : luc (2*k+2) (k+1)=2 := by rw [show 2*k+2=2*(k+1) by omega, luc_even _ (by omega)]
    simp [lucTerm, show 2*(k+1)=2*k+2 by omega,
      luc_even k hk, h2, pow_succ]
    ring
  · simp [lucTerm, show ¬ 2*(k+1) ≤ n+2 by omega, show ¬ 2*(k+1) ≤ n+1 by omega, h.not_ge]

private def lucSum (a b : R) (n : ℕ) : R := ∑ k ∈ range (n+1), lucTerm a b n k

private theorem sum_step (a b : R) (n : ℕ) (hn : 0 < n) :
    lucSum a b (n+2) = a*lucSum a b (n+1) + b*lucSum a b n := by
  have head : lucTerm a b (n+2) 0 = a*lucTerm a b (n+1) 0 := by
    simp [lucTerm, luc, pow_succ]; ring
  have h : lucSum a b (n+2) =
      (∑ k ∈ range (n+1), lucTerm a b (n+2) (k+1)) + lucTerm a b (n+2) 0 := by
    rw [lucSum, sum_range_succ' _ (n+2), sum_range_succ _ (n+1)]
    simp [lucTerm, show ¬ 2*(n+1+1) ≤ n+2 by omega]
  rw [h, head]
  simp_rw [term_step a b hn, sum_add_distrib]
  rw [← mul_sum, ← mul_sum]
  unfold lucSum
  rw [sum_range_succ' _ (n+1)]
  ring

/-- Power sums of the two roots of the quadratic, with the explicit Lucas coefficients. -/
theorem lucas_roots (n : ℕ) (hn : 0 < n) (x y : R) :
    (∑ k ∈ range (n/2+1), (luc n k : R)*(x+y)^(n-2*k)*(-(x*y))^k) = x^n+y^n := by
  have h (m : ℕ) : lucSum (x+y) (-(x*y)) (m+1) = x^(m+1)+y^(m+1) := by
    induction m using Nat.twoStepInduction with
    | zero => simp [lucSum, lucTerm, luc, sum_range_succ]
    | one => norm_num [lucSum, lucTerm, luc, sum_range_succ]; ring
    | more m h0 h1 =>
      rw [sum_step _ _ (m+1) (by omega), h1, h0]
      ring
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  rw [← h]
  let t := lucTerm (x+y) (-(x*y)) (m+1)
  have cut : (∑ k ∈ range ((m+1)/2+1), t k) = lucSum (x+y) (-(x*y)) (m+1) :=
    sum_subset (range_mono (by omega)) fun k _ hk => by
      have := mem_range.not.mp hk
      simp [t, lucTerm, show ¬ 2*k ≤ m+1 by omega]
  rw [← cut]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  simp [t, lucTerm, show 2*k ≤ m+1 by omega]

end P09
