import P04_A172572.EdgeCounts
import Mathlib.Algebra.BigOperators.ModEq

open Finset

namespace P04_A172572

private abbrev edgeIndices (N : ℕ) :=
  (univ : Finset (Fin 15 → Fin (N+1))).filter
    (fun k => ∀ v, deg (fun e => (k e : ℕ)) v = N)

private lemma deg_scale (p : ℕ) (b : Fin 15 → ℕ) (v : Fin 6) :
    deg (fun e => p * b e) v = p * deg b v := by
  simp only [deg, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private def scaleIndex (p N : ℕ) (b : Fin 15 → Fin (N+1)) (e : Fin 15) : Fin (p*N+1) :=
  ⟨p * b e, Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (b e).isLt))⟩

/-- Multiples of `p` correspond bijectively to the smaller degree vectors.
The valuation bound annihilates every other summand modulo `p^(2r)`. -/
theorem edgeSum_scale (p n t : ℕ) (hp : p.Prime) (hn : 0 < n)
    (hterm : ∀ b : Fin 15 → ℕ, (∀ v, deg b v = n * p ^ t) →
      mult (fun e => p * b e) ≡ mult b [MOD p ^ (2 * (t+1))]) :
    edgeSum (p * (n * p ^ t)) ≡ edgeSum (n * p ^ t) [MOD p ^ (2 * (t+1))] := by
  classical
  let N := n * p ^ t
  let A := edgeIndices (p*N)
  let B := edgeIndices N
  let scaled (k : Fin 15 → Fin (p*N+1)) := ∀ e, p ∣ (k e : ℕ)
  let F (k : Fin 15 → Fin (p*N+1)) := mult (fun e => (k e : ℕ))
  let q := p ^ (2*(t+1))
  change (∑ k ∈ A, F k) ≡ (∑ b ∈ B, mult (fun e => (b e : ℕ))) [MOD q]
  have hrest : (∑ k ∈ A.filter (fun k => ¬ scaled k), F k) ≡ 0 [MOD q] := by
    apply Nat.ModEq.sum_zero
    intro k hk
    obtain ⟨ha, hbad⟩ := mem_filter.mp hk
    change ¬ ∀ e, p ∣ (k e : ℕ) at hbad
    push Not at hbad
    let : Fact p.Prime := ⟨hp⟩
    have hv := val_bound p (fun e => (k e : ℕ)) (p * N) (t+1) 0
      (Nat.mul_pos hp.pos (Nat.mul_pos hn (pow_pos hp.pos _))) (mem_filter.mp ha).2
      (by use n; dsimp [N]; ring) (by simpa using hbad)
    exact Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow p (by simpa using hv)).trans pow_padicValNat_dvd)
  have hchange : (∑ k ∈ A.filter scaled, F k) =
      ∑ b ∈ B, mult (fun e => p * (b e : ℕ)) := by
    symm
    apply sum_bij (fun b _ => scaleIndex p N b)
    · intro b hb
      have hd := (mem_filter.mp hb).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩, fun e => dvd_mul_right _ _⟩
      change deg (fun e => p * (b e : ℕ)) v = _
      rw [deg_scale, hd]
    · intro a _ b _ h
      funext e
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos (congrArg Fin.val (congrFun h e)))
    · intro k hk
      obtain ⟨ha, hdiv⟩ := mem_filter.mp hk
      let b (e : Fin 15) : Fin (N+1) := ⟨(k e : ℕ) / p, Nat.lt_succ_of_le (by
        apply (Nat.le_of_mul_le_mul_left _ hp.pos)
        rw [Nat.mul_div_cancel' (hdiv e)]
        exact Nat.le_of_lt_succ (k e).isLt)⟩
      have hkb (e : Fin 15) : p * (b e : ℕ) = (k e : ℕ) := Nat.mul_div_cancel' (hdiv e)
      have hd := (mem_filter.mp ha).2
      refine ⟨b, mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩, funext fun e => Fin.ext (hkb e)⟩
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← deg_scale, show (fun e => p * (b e : ℕ)) = (fun e => (k e : ℕ)) from funext hkb, hd]
    · intro b _
      rfl
  rw [← sum_filter_add_sum_filter_not A scaled F, hchange]
  simpa only [add_zero] using (Nat.ModEq.sum (fun b hb => hterm _ (mem_filter.mp hb).2)).add hrest

end P04_A172572
