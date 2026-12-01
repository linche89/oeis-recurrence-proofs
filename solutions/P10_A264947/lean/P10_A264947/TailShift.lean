import P10_A264947.StateRows

/-! A nonzero relation among a fixed number of successive shifts gives a relation
with a nonzero last coefficient. Remove a trailing zero by induction, then evaluate
the shorter relation one index later and insert a zero at the start. -/

namespace P10_A264947
open Polynomial Finset

theorem move_to_last {k : ℕ} (p : Fin (k+1) → ℤ[X]) (hp : p ≠ 0) (a : ℕ → ℚ)
    (hr : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin (k+1), (((p i).eval (n:ℤ) : ℤ) : ℚ)*a (n+i) = 0) :
    ∃ q : Fin (k+1) → ℤ[X], q (Fin.last k) ≠ 0 ∧
      ∀ n : ℕ, 1 ≤ n → ∑ i : Fin (k+1), (((q i).eval (n:ℤ) : ℤ) : ℚ)*a (n+i) = 0 := by
  induction k with
  | zero =>
    refine ⟨p, ?_, hr⟩
    intro h
    apply hp
    funext i
    have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    rw [hi]
    exact h
  | succ k ih =>
    by_cases hlast : p (Fin.last (k+1)) = 0
    · let r (i : Fin (k+1)) := p i.castSucc
      have hnon : r ≠ 0 := by
        intro h
        apply hp
        funext i
        refine Fin.lastCases hlast (fun j => ?_) i
        exact congrFun h j
      have hrec (n : ℕ) (hn : 1 ≤ n) :
          ∑ i : Fin (k+1), (((r i).eval (n:ℤ) : ℤ) : ℚ)*a (n+i) = 0 := by
        have h := hr n hn
        rw [Fin.sum_univ_castSucc, hlast] at h
        simpa [r] using h
      obtain ⟨s, hs, he⟩ := ih r hnon hrec
      let q : Fin (k+1+1) → ℤ[X] := Fin.cons 0 (fun i => shifted 1 (s i))
      refine ⟨q, ?_, ?_⟩
      · change shifted 1 (s (Fin.last k)) ≠ 0
        exact shifted_ne_zero 1 hs
      · intro n hn
        change ∑ i, evNat n (q i)*a (n+i) = 0
        rw [Fin.sum_univ_succ]
        simp only [q, Fin.cons_zero, Fin.cons_succ, map_zero, zero_mul, zero_add, evNat_shifted]
        have h := he (n+1) (by omega)
        change ∑ i, evNat (n+1) (s i)*a ((n+1)+i) = 0 at h
        convert h using 1
        apply sum_congr rfl
        intro i _
        rw [Fin.val_succ]
        congr 2
        omega
    · exact ⟨p, hlast, hr⟩

end P10_A264947
