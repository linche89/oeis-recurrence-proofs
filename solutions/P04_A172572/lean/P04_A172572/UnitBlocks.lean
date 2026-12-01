import P04_A172572.EdgeCounts
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Associated

/-! Products of the factors prime to `p` in factorials, and the block
congruence used to compare a multinomial coefficient with its dilation. -/
namespace P04_A172572
open Finset

private def unitFactor (p j : ℕ) := if p ∣ j then 1 else j

/-- Product of the integers from 1 through `n` not divisible by `p`. -/
def U (p n : ℕ) : ℕ := ∏ j ∈ range (n+1), unitFactor p j

theorem not_dvd_U {p : ℕ} (hp : p.Prime) (n : ℕ) : ¬p ∣ U p n := by
  unfold U
  apply hp.prime.not_dvd_finsetProd
  intro j _
  by_cases h : p ∣ j <;> simp [unitFactor, h, hp.not_dvd_one]

private theorem factorial_split (p n : ℕ) :
    n.factorial = U p n * p^(n/p) * (n/p).factorial := by
  induction n with
  | zero => simp [U, unitFactor]
  | succ n ih =>
    have hu : U p (n+1) = U p n * unitFactor p (n+1) := prod_range_succ _ _
    rw [Nat.factorial_succ, hu, ih]
    by_cases h : p ∣ n+1
    · have he := Nat.div_mul_cancel h
      rw [Nat.succ_div_of_dvd h] at he ⊢
      rw [unitFactor, if_pos h, mul_one, Nat.factorial_succ, pow_succ]
      nth_rw 1 [← he]
      ring
    · rw [Nat.succ_div_of_not_dvd h, unitFactor, if_neg h]
      ring

theorem factorial_mul_split {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p*m).factorial = U p (p*m) * p^m * m.factorial := by
  simpa [Nat.mul_div_cancel_left _ hp.pos] using factorial_split p (p*m)

/-- Clearing the two unit products gives the scaled multinomial ratio exactly. -/
theorem mult_unit_ratio {p : ℕ} (hp : p.Prime) (b : Fin 15 → ℕ) :
    mult (fun e => p*b e) * (∏ e, U p (p*b e)) =
      mult b * U p (p * ∑ e, b e) := by
  let B := ∑ e, b e
  let D := ∏ e, (b e).factorial
  have h₁ := Nat.multinomial_spec univ (fun e => p*b e)
  have h₂ := Nat.multinomial_spec univ b
  change D * mult b = B.factorial at h₂
  simp only [← mul_sum, factorial_mul_split hp, prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    at h₁
  change (∏ e, U p (p*b e)) * p^B * D * mult (fun e => p*b e) =
    U p (p*B) * p^B * B.factorial at h₁
  rw [← h₂] at h₁
  have hD : 0 < D := prod_pos (fun _ _ => Nat.factorial_pos _)
  have hP : 0 < p^B := pow_pos hp.pos _
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hP hD)
  calc
    _ = (∏ e, U p (p*b e)) * p^B * D * mult (fun e => p*b e) := by ring
    _ = _ := h₁
    _ = _ := by ring

private def blockUnits (p q : ℕ) : Finset ℕ := (range q).filter fun j => ¬p ∣ j

private lemma reflected_mem {p q j : ℕ} (hpq : p ∣ q) (hj : j ∈ blockUnits p q) :
    q-j ∈ blockUnits p q := by
  obtain ⟨hlt, hnd⟩ := mem_filter.mp hj
  replace hlt := mem_range.mp hlt
  have hpos : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact hnd (dvd_zero _))
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), fun hd => hnd ?_⟩
  have he : q-(q-j) = j := by omega
  exact he ▸ Nat.dvd_sub hpq hd

private lemma no_fixed_unit {p s : ℕ} (hp : p.Prime) (hq : 2 < p^(s+1))
    {j : ℕ} (hj : j ∈ blockUnits p (p^(s+1))) : p^(s+1)-j ≠ j := by
  obtain ⟨hlt, hnd⟩ := mem_filter.mp hj
  replace hlt := mem_range.mp hlt
  intro he
  have he' : p^(s+1) = 2*j := by omega
  have hpq : p ∣ p^(s+1) := by rw [pow_succ]; exact dvd_mul_left _ _
  rw [he'] at hpq
  have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((hp.dvd_mul.mp hpq).resolve_right hnd)
  subst p
  cases s with
  | zero => norm_num at hq
  | succ s =>
    rw [pow_succ, pow_succ] at he'
    exact hnd ⟨2^s, by omega⟩

private theorem paired_product {p s : ℕ} (hp : p.Prime) (hq : 2 < p^(s+1)) (f : ℕ → ℕ) :
    let q := p^(s+1)
    (∏ j ∈ blockUnits p q, f j) =
      ∏ j ∈ (blockUnits p q).filter (fun j => j < q-j), f j * f (q-j) := by
  intro q
  have hd : p ∣ q := by dsimp [q]; rw [pow_succ]; exact dvd_mul_left _ _
  let S := blockUnits p q
  change (∏ j ∈ S, f j) = _
  calc
    _ = (∏ j ∈ S with j < q-j, f j) * ∏ j ∈ S with ¬j < q-j, f j :=
      (prod_filter_mul_prod_filter_not S _ f).symm
    _ = (∏ j ∈ S with j < q-j, f j) * ∏ j ∈ S with j < q-j, f (q-j) := by
      congr 1
      apply prod_bij' (fun j _ => q-j) (fun j _ => q-j)
      · intro j hj
        obtain ⟨hm, h⟩ := mem_filter.mp hj
        have hl := mem_range.mp (mem_filter.mp hm).1
        have hn := no_fixed_unit hp hq hm
        change q-j ≠ j at hn
        exact mem_filter.mpr ⟨reflected_mem hd hm, by omega⟩
      · intro j hj
        obtain ⟨hm, h⟩ := mem_filter.mp hj
        have hl := mem_range.mp (mem_filter.mp hm).1
        exact mem_filter.mpr ⟨reflected_mem hd hm, by omega⟩
      · intro j hj; have := mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1; omega
      · intro j hj; have := mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1; omega
      · intro j hj; have := mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1
        congr 1; omega
    _ = _ := (prod_mul_distrib).symm

private lemma unit_block_product {p q : ℕ} (hq : p ∣ q) (h : ℕ) :
    (∏ j ∈ range q, unitFactor p (h*q+j)) = ∏ j ∈ blockUnits p q, (h*q+j) := by
  have hd : p ∣ h*q := dvd_mul_of_dvd_right hq h
  simp [blockUnits, Finset.prod_filter, unitFactor, ← Nat.dvd_add_iff_right hd]

private lemma U_at_multiple {p q : ℕ} (hq : p ∣ q) :
    U p q = ∏ j ∈ range q, unitFactor p j := by simp [U, prod_range_succ, unitFactor, hq]

/-- Each full block of width `p^(s+1)>2` contributes the same unit
product modulo the square of the block width. -/
theorem unitBlock_congr (p s a : ℕ) (hp : p.Prime) (hq : 2 < p^(s+1)) :
    U p (p^(s+1)*a) ≡ U p (p^(s+1))^a [MOD (p^(s+1))^2] := by
  let q := p^(s+1)
  have hd : p ∣ q := by dsimp [q]; rw [pow_succ]; exact dvd_mul_left _ _
  change U p (q*a) ≡ U p q ^ a [MOD q^2]
  induction a with
  | zero => simp [U, unitFactor, Nat.ModEq.refl]
  | succ a ih =>
    rw [Nat.mul_succ, U_at_multiple (dvd_add (dvd_mul_of_dvd_left hd _) hd),
      prod_range_add, ← U_at_multiple (dvd_mul_of_dvd_left hd _), pow_succ]
    apply ih.mul
    rw [Nat.mul_comm q a, unit_block_product hd, U_at_multiple hd]
    have hz := unit_block_product hd 0
    simp only [zero_mul, zero_add] at hz
    rw [hz, paired_product hp hq (fun j => a*q+j), paired_product hp hq (fun j => j)]
    apply Nat.ModEq.prod
    intro j hj
    have hjq := mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1
    change j < q at hjq
    change (a*q+j)*(a*q+(q-j)) ≡ j*(q-j) [MOD q^2]
    rw [Nat.modEq_iff_dvd]
    refine ⟨-((a : ℤ)^2+a), ?_⟩
    push_cast
    rw [Int.natCast_sub hjq.le]
    ring

/-- At the exceptional block width two the unit product is the odd double factorial. -/
theorem U_two_eq_oddProd (a : ℕ) : (U 2 (2*a) : ℤ) = oddProd a := by
  induction a with
  | zero => simp [U, unitFactor, oddProd]
  | succ a ih =>
    have he : U 2 (2*(a+1)) = U 2 (2*a) * (2*a+1) := by
      rw [show 2*(a+1) = (2*a+1)+1 by omega]
      change (∏ j ∈ range ((2*a+1)+1+1), unitFactor 2 j) = _
      rw [prod_range_succ, prod_range_succ]
      have h₁ : ¬2 ∣ 2*a+1 := by omega
      have h₂ : 2 ∣ (2*a+1)+1 := by omega
      simp only [unitFactor, h₁, h₂, if_true, if_false, mul_one, U]
    rw [he, Nat.cast_mul, ih, oddProd]
    push_cast
    rfl

end P04_A172572
