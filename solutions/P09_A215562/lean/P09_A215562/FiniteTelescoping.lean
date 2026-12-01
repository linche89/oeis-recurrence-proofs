import P09_A215562.ShiftCertificate

namespace P09.Telescope

open Finset PolyCert

/-- Accumulate the one-row identities by multiplication, so zeros of the
summand or of its shift numerator never need cancellation. -/
private lemma scale_rows {α : ℚ} {r n l : ℕ} (V : ℕ → ℕ → ℚ) (j k : ℕ)
    (hs : ∀ i < r, (downDen α).eval (n+i : ℕ) l * V (n+i) l =
      (downNum α).eval (n+i : ℕ) l * V (n+i+1) l)
    (hjk : j+k ≤ r) :
    (segment (downDen α) 0 (j+k)).eval n l * V (n+j) l =
      (segment (downDen α) 0 j).eval n l * (segment (downNum α) j k).eval n l *
      V (n+(j+k)) l := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi := ih (by omega)
    have h := hs (j+k) (by omega)
    rw [Nat.add_succ, segment_succ, segment_succ]
    simp only [zero_add, Nat.cast_add] at h ⊢
    rw [← Nat.add_assoc n (j+k) 1]
    linear_combination (downDen α).eval ((n : ℚ) + ((j : ℚ)+k)) l * hi +
      (segment (downDen α) 0 j).eval n l * (segment (downNum α) j k).eval n l * h

/-- Sum a pair of polynomial shift certificates over the full integer support
of the largest shift. The sequence and its reduced summand are arbitrary. -/
theorem finite_telescoping {α : ℚ} {r n : ℕ} {op : List P1} {A B D N X : P2}
    {s : ℕ → ℚ} {V : ℕ → ℕ → ℚ}
    (ha : 0 ≤ α) (hn : r+2 ≤ n) (hlen : op.length ≤ r+1)
    (hid : ShiftIdentities α r op A B D N)
    (h22 : ∀ x y : ℚ, A.eval x y * X.eval x (y+1) - B.eval x y * X.eval x y = N.eval x y)
    (hD : ∀ l : ℕ, l ≤ n+r → D.eval n l ≠ 0)
    (hB : B.eval n 0 = 0) (hend : V (n+r) (n+r) = 0)
    (hs : ∀ j ≤ r, s (n+j) = ∑ l ∈ range (n+r), weight (n+j : ℕ) l * V (n+j) l)
    (hdown : ∀ i < r, ∀ l < n+r,
      (downDen α).eval (n+i : ℕ) l * V (n+i) l =
      (downNum α).eval (n+i : ℕ) l * V (n+i+1) l)
    (hright : ∀ l < n+r,
      rightDen.eval (n+r : ℕ) l * V (n+r) (l+1) =
      (rightNum α).eval (n+r : ℕ) l * V (n+r) l) :
    opApply op s n = 0 := by
  let flux (l : ℕ) := V (n+r) l * B.eval n l * X.eval n l / D.eval n l
  have local_step (l : ℕ) (hl : l < n+r) :
      (∑ j ∈ range op.length, (op.getD j []).eval n * (weight (n+j : ℕ) l * V (n+j) l)) =
        flux (l+1) - flux l := by
    let den (k : ℕ) := (segment (downDen α) 0 k).eval n l
    have hden (k : ℕ) : den k ≠ 0 := by
      induction k with
      | zero => simp [den]
      | succ k ih =>
        change (segment (downDen α) 0 (k+1)).eval n l ≠ 0
        rw [segment_succ, zero_add]
        apply mul_ne_zero ih
        have hlq : (l : ℚ)+1 ≤ (n : ℚ)+r := by exact_mod_cast (show l+1 ≤ n+r by omega)
        have hnq : (r : ℚ)+2 ≤ n := by exact_mod_cast hn
        have hkq : 0 ≤ (k : ℚ) := by positivity
        rw [downDen_eval]
        repeat' apply mul_ne_zero
        all_goals try apply pow_ne_zero
        all_goals first | positivity | linarith
    have weighted (j : ℕ) (hj : j ∈ range op.length) :
        den r * (weight (n+j : ℕ) l * V (n+j) l) = (scaled α r j).eval n l * V (n+r) l := by
      have hjr : j ≤ r := by rw [mem_range] at hj; omega
      have ht := scale_rows (α := α) (r := r) (n := n) (l := l) V j (r-j)
        (fun i hi => hdown i hi l hl) (by omega)
      rw [Nat.add_sub_of_le hjr] at ht
      rw [scaled_eval, Nat.cast_add]
      dsimp [den]
      linear_combination weight ((n : ℚ)+j) l * ht
    obtain ⟨hshift, hratio⟩ := hid n l
    have hsum : D.eval n l *
        (∑ j ∈ range op.length, (op.getD j []).eval n * (weight (n+j : ℕ) l * V (n+j) l)) =
        N.eval n l * V (n+r) l := by
      apply mul_left_cancel₀ (hden r)
      calc
        _ = D.eval n l *
            (∑ j ∈ range op.length, (op.getD j []).eval n * ((scaled α r j).eval n l * V (n+r) l)) := by
          rw [mul_left_comm, mul_sum]
          congr 1
          refine sum_congr rfl (fun j hj => ?_)
          rw [mul_left_comm, weighted j hj]
        _ = _ := by
          simp_rw [← mul_assoc _ ((scaled α r _).eval _ _) (V _ _)]
          rw [← sum_mul, ← mul_assoc, hshift]
          dsimp [den]
          ring
    have hr := hright l hl
    simp only [Nat.cast_add] at hr
    have hrden : rightDen.eval ((n : ℚ)+r) l ≠ 0 := by
      rw [rightDen_eval]
      have hlq : (l : ℚ)+1 ≤ (n : ℚ)+r := by exact_mod_cast (show l+1 ≤ n+r by omega)
      have hnq : (r : ℚ)+2 ≤ n := by exact_mod_cast hn
      have hrq : 0 ≤ (r : ℚ) := by positivity
      repeat' apply mul_ne_zero
      all_goals try apply pow_ne_zero
      all_goals first | positivity | linarith
    have d0 := hD l (by omega)
    have d1 := hD (l+1) (by omega)
    push_cast at d1
    have hflux : flux (l+1) = V (n+r) l * A.eval n l * X.eval n ((l : ℚ)+1) / D.eval n l := by
      dsimp [flux]; push_cast
      field_simp [d0, d1]
      apply mul_left_cancel₀ hrden
      linear_combination (D.eval n l * B.eval n ((l : ℚ)+1) * X.eval n ((l : ℚ)+1)) * hr +
        V (n+r) l * X.eval n ((l : ℚ)+1) * hratio
    rw [hflux]
    dsimp [flux]
    rw [← sub_div, eq_div_iff d0]
    linear_combination hsum - V (n+r) l * h22 n l
  unfold opApply
  calc
    _ = ∑ j ∈ range op.length, ∑ l ∈ range (n+r),
        (op.getD j []).eval n * (weight (n+j : ℕ) l * V (n+j) l) := by
      refine sum_congr rfl (fun j hj => ?_)
      rw [mem_range] at hj
      rw [hs j (by omega), mul_sum]
    _ = ∑ l ∈ range (n+r), (flux (l+1) - flux l) := by
      rw [sum_comm]
      exact sum_congr rfl (fun l hl => local_step l (mem_range.mp hl))
    _ = 0 := by rw [sum_range_sub]; simp [flux, hB, hend]

end P09.Telescope
