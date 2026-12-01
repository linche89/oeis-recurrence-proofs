import Mathlib

namespace P10_A264947
open Polynomial Finset

/-- Evaluation of an integer polynomial at a natural number, as a rational scalar. -/
noncomputable def evNat (n : ℕ) : ℤ[X] →+* ℚ :=
  (Int.castRingHom ℚ).comp (Polynomial.evalRingHom (n:ℤ))

noncomputable def shifted (s : ℕ) (p : ℤ[X]) := p.comp (X+C (s:ℤ))

theorem evNat_shifted (n s : ℕ) (p : ℤ[X]) : evNat n (shifted s p) = evNat (n+s) p := by
  change ((Polynomial.eval _ _ : ℤ) : ℚ) = _
  simp [shifted, Polynomial.eval_comp, evNat]

theorem shifted_ne_zero (s : ℕ) {p : ℤ[X]} (h : p≠0) : shifted s p ≠ 0 := by
  intro hz
  have e := congrArg (fun q : ℤ[X] => q.comp (X-C (s:ℤ))) hz
  apply h
  simpa [shifted, Polynomial.comp_assoc] using e

/-- Every shift of one component has a polynomial representation against its first
d shifts. Products of the previous denominators clear the recurrence without
division, including when one specializes to a root of a denominator. -/
theorem cleared_component {d : ℕ} (p : Fin (d+1) → ℤ[X]) (f : ℕ → ℚ)
    (hp : p (Fin.last d) ≠ 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (∑ i : Fin d, evNat n (p i.castSucc) * f (n+i)) +
        evNat n (p (Fin.last d)) * f (n+d) = 0)
    (k : ℕ) : ∃ (B : ℤ[X]) (w : Fin d → ℤ[X]), B≠0 ∧
      ∀ n : ℕ, 1 ≤ n → (∑ j, evNat n (w j) * f (n+j)) = evNat n B * f (n+k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k<d
    · let i : Fin d := ⟨k,hk⟩
      refine ⟨1, fun j => if i=j then 1 else 0, one_ne_zero, ?_⟩
      intro n _
      simp only [map_one]
      rw [sum_eq_single i]
      · simp [i]
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    let s := k-d
    have sd : s+d=k := by dsimp [s]; omega
    have pred (i : Fin d) : s+i.val<k := by omega
    choose den w nz hw using fun i : Fin d => ih (s+i.val) (pred i)
    let other (i : Fin d) := ∏ z ∈ univ.erase i, den z
    let allD := ∏ i, den i
    have split (i : Fin d) : other i * den i = allD := prod_erase_mul _ _ (mem_univ _)
    let a (i : Fin d) := shifted s (p i.castSucc)
    let lead := shifted s (p (Fin.last d))
    refine ⟨allD * lead, fun j => -∑ i, a i * other i * w i j,
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => nz i) (shifted_ne_zero s hp), ?_⟩
    intro n hn
    have per (i : Fin d) : evNat n (a i * other i) * (∑ j, evNat n (w i j)*f (n+j)) =
        evNat n allD * (evNat (n+s) (p i.castSucc)*f (n+s+i)) := by
      rw [hw i n hn, map_mul, ← split i, map_mul, show n+(s+i)=n+s+i by omega]
      simp only [a, evNat_shifted]
      ring
    have hr := hrec (n+s) (by omega)
    calc (∑ j, evNat n (-(∑ i, a i*other i*w i j)) * f (n+j)) =
        -(∑ i, evNat n (a i*other i) * (∑ j, evNat n (w i j)*f (n+j))) := by
          simp only [map_neg, map_sum, sum_mul, neg_mul, sum_neg_distrib, mul_sum, map_mul]
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
          ring
      _ = -(evNat n allD * ∑ i : Fin d, evNat (n+s) (p i.castSucc)*f (n+s+i)) := by
        simp only [per, mul_sum]
      _ = evNat n (allD*lead)*f (n+k) := by
        rw [map_mul, show evNat n lead=evNat (n+s) (p (Fin.last d)) from evNat_shifted ..,
          show n+k=n+s+d by omega]
        linear_combination -(evNat n allD)*hr

end P10_A264947
