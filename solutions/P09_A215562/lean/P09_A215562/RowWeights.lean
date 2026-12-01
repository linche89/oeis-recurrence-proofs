import P09_A215562.Row
import Mathlib.Tactic

namespace P09
open Finset

private lemma luc_factor (n k : ℕ) (hn : 0 < n) (hk : 2*k ≤ n) :
    luc n k * k.factorial * (n-2*k).factorial = n * (n-k-1).factorial := by
  cases k with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [luc, Nat.factorial_succ]
  | succ k =>
    let d := n-(k+1)-1
    have hd : n-(k+1) = d+1 := by dsimp [d]; omega
    have h0 := Nat.choose_mul_factorial_mul_factorial (show k+1 ≤ n-(k+1) by omega)
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ d by dsimp [d]; omega)
    rw [show n-(k+1)-(k+1)=n-2*(k+1) by omega] at h0
    rw [show d-k=n-2*(k+1) by dsimp [d]; omega] at h1
    change ((n-(k+1)).choose (k+1) + (if k+1=0 then 0 else d.choose (k+1-1))) *
      (k+1).factorial * (n-2*(k+1)).factorial = n*d.factorial
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, add_mul, h0]
    rw [hd, Nat.factorial_succ d]
    have h2 : d.choose k * (k+1).factorial * (n-2*(k+1)).factorial = (k+1)*d.factorial := by
      rw [Nat.factorial_succ k, ← h1]
      ring
    rw [h2, ← add_mul]
    congr 1
    dsimp [d]
    omega

private lemma choose_rat_factor (a b : ℕ) (h : b ≤ a) :
    (a.choose b : ℚ) = a.factorial / ((b.factorial:ℚ)*(a-b).factorial) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private lemma row_scalar (n s t : ℕ) (hn : 0 < n) (hst : 3*s+2*t ≤ n) :
    (n:ℚ) * rFactor n s t =
      (luc n (s+t) : ℚ) * (n-2*(s+t)).choose s * (s+t).choose s := by
  let k := s+t
  let a := n-2*k
  have hk : 2*k ≤ n := by dsimp [k]; omega
  have hs : s ≤ a := by dsimp [a,k]; omega
  have hsk : s ≤ k := by dsimp [k]; omega
  have ee : (luc n k : ℚ) * k.factorial * a.factorial = (n:ℚ)*(n-k-1).factorial := by
    exact_mod_cast luc_factor n k hn hk
  change (n:ℚ) * rFactor n s t = (luc n k : ℚ) * a.choose s * k.choose s
  rw [choose_rat_factor a s hs, choose_rat_factor k s hsk]
  unfold rFactor
  rw [show n-s-t-1 = n-k-1 by dsimp [k]; omega,
    show n-3*s-2*t = a-s by dsimp [a,k]; omega, show k-s=t by dsimp [k]; omega]
  field_simp
  linear_combination -ee

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private def leftWeight (n s t : ℕ) (v : R) : R :=
  n * (algebraMap ℚ R (rFactor n s t) * v^(s+t) * (1+2*v)^(n-3*s-2*t) * (1-v)^t)

private def rightWeight (n k s : ℕ) (v : R) : R :=
  (luc n k : R) * ((n-2*k).choose s * (k.choose s : R) *
    (1+2*v)^(n-2*k-s) * (v*(1-v))^(k-s) * v^s)

private lemma weight_eq (n s t : ℕ) (hn : 0 < n) (hst : 3*s+2*t ≤ n) (v : R) :
    leftWeight n s t v = rightWeight n (s+t) s v := by
  have h := congrArg (algebraMap ℚ R) (row_scalar n s t hn hst)
  simp only [map_mul, map_natCast] at h
  simp only [leftWeight, rightWeight, Nat.add_sub_cancel_left, mul_pow, pow_add]
  rw [show n-2*(s+t)-s = n-3*s-2*t by omega]
  linear_combination v^s*v^t*(1+2*v)^(n-3*s-2*t)*(1-v)^t * h

private abbrev Pair := (_ : ℕ) × ℕ
private def leftPairs (n : ℕ) : Finset Pair :=
  (range (n/3+1)).sigma fun s => (range (n/2+1)).filter (fun t => 3*s+2*t ≤ n)
private def rightPairs (n : ℕ) : Finset Pair :=
  (range (n/2+1)).sigma fun k => (range (n-2*k+1)).filter (fun s => s ≤ k)

private lemma left_mem (n s t : ℕ) : (⟨s,t⟩ : Pair) ∈ leftPairs n ↔ 3*s+2*t ≤ n := by
  simp only [leftPairs, mem_sigma, mem_range, mem_filter]
  omega

private lemma right_mem (n k s : ℕ) : (⟨k,s⟩ : Pair) ∈ rightPairs n ↔ s ≤ k ∧ 2*k+s ≤ n := by
  simp only [rightPairs, mem_sigma, mem_range, mem_filter]
  omega

/-- Reindex the double sum by the total number k=s+t of double steps. -/
theorem rowR_eq_luc (n : ℕ) (hn : 0 < n) (v : R) :
    (n:R) * rowR n v = ∑ k ∈ range (n/2+1), (luc n k:R) * balancedWeight v (n-2*k) k := by
  calc
    _ = ∑ p ∈ leftPairs n, leftWeight n p.1 p.2 v := by
      simp only [rowR, leftPairs, sum_sigma, sum_filter, leftWeight, mul_sum]
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro t _
      split_ifs <;> simp
    _ = ∑ p ∈ rightPairs n, rightWeight n p.1 p.2 v := by
      refine sum_bij (fun (p : Pair) _ => (⟨p.1+p.2,p.1⟩ : Pair)) ?_ ?_ ?_ ?_
      · rintro ⟨s,t⟩ hp
        have := (left_mem n s t).mp hp
        exact (right_mem n (s+t) s).mpr (by omega)
      · rintro ⟨s,t⟩ _ ⟨s',t'⟩ _ e
        have h := congrArg Sigma.fst e
        have h' := congrArg (fun p : Pair => p.2) e
        dsimp at h h'
        obtain rfl : s = s' := h'
        obtain rfl : t = t' := by omega
        rfl
      · rintro ⟨k,s⟩ hp
        have h := (right_mem n k s).mp hp
        refine ⟨⟨s,k-s⟩, (left_mem n s (k-s)).mpr (by omega), ?_⟩
        dsimp
        rw [show s+(k-s)=k by omega]
      · rintro ⟨s,t⟩ hp
        exact weight_eq n s t hn ((left_mem n s t).mp hp) v
    _ = _ := by
      simp only [rightPairs, sum_sigma, sum_filter, rightWeight, balancedWeight, mul_sum]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro s _
      split_ifs with h
      · rfl
      · simp [Nat.choose_eq_zero_of_lt (by omega : k<s)]

end P09
