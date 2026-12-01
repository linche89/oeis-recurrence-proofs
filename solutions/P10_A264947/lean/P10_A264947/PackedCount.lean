import P10_A264947.RowPolynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Exact binary packing of the proper-row polynomial. The first three
content degrees are packed in radix `4*n+1`. A coefficient fits in `8*n+1`
bits because there are at most `4^(4*n)` labelled arrays. -/
namespace P10_A264947.Packed
open Finset

private theorem digit_count {α : Type*} [DecidableEq α] (s : Finset α) (e : α → ℕ)
    (B k : ℕ) (hB : 1 < B) (hc : s.card < B) :
    (∑ x ∈ s, B^(e x)) / B^k % B = (s.filter (fun x => e x = k)).card := by
  classical
  let low := s.filter (fun x => e x < k)
  let mid := s.filter (fun x => e x = k)
  let high := s.filter (fun x => k < e x)
  have split : (∑ x ∈ s, B^(e x)) =
      (∑ x ∈ low, B^(e x)) + mid.card * B^k + ∑ x ∈ high, B^(e x) := by
    have hm : mid.card * B^k = ∑ x ∈ mid, B^k := by simp
    rw [hm]
    simp only [low, mid, high, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases lt_trichotomy (e x) k with h|h|h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have hlow : (∑ x ∈ low, B^(e x)) < B^k := by
    cases k with
    | zero => simp [low]
    | succ k =>
      calc
        _ ≤ ∑ _x ∈ low, B^k := by
          apply sum_le_sum
          intro x hx
          exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_filter.mp hx).2)
        _ = low.card * B^k := by simp
        _ < B * B^k := Nat.mul_lt_mul_of_pos_right
          ((card_filter_le _ _).trans_lt hc) (pow_pos (by omega) _)
        _ = _ := by rw [pow_succ, Nat.mul_comm]
  have hh : B^(k+1) ∣ ∑ x ∈ high, B^(e x) := by
    apply dvd_sum
    intro x hx
    exact pow_dvd_pow _ (mem_filter.mp hx).2
  obtain ⟨z, hz⟩ := hh
  have hm : mid.card < B := (card_filter_le _ _).trans_lt hc
  rw [split, hz, pow_succ]
  have he : (∑ x ∈ low, B^(e x)) + mid.card * B^k + B^k*B*z =
      (∑ x ∈ low, B^(e x)) + B^k*(mid.card + B*z) := by ring
  rw [he, Nat.add_mul_div_left _ _ (pow_pos (by omega) _), Nat.div_eq_of_lt hlow,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

private def encode (R : ℕ) (c : ColorContent) := c 1 + R*(c 2 + R*c 3)
private def target (R n : ℕ) := n + R*(n+R*n)
private def colors (f : Arr n) : ColorContent := ∑ r, rowContent (f r)

private theorem color_total {n : ℕ} (f : Arr n) : ∑ v, colors f v = 4*n := by
  have row_sum (w : Fin n → Fin 4) : ∑ v, rowContent w v = n := by
    simp only [rowContent, card_filter]
    rw [sum_comm]
    simp
  simp only [colors, Finset.sum_apply]
  rw [sum_comm]
  simp [row_sum]

private theorem code_balanced {n : ℕ} (f : Arr n) :
    encode (4*n+1) (colors f) = target (4*n+1) n ↔ Balanced f := by
  let R := 4*n+1
  have hr : 0 < R := by dsimp [R]; omega
  have hn : n < R := by dsimp [R]; omega
  have hc (j : Fin 4) : colors f j < R := by
    have h := single_le_sum (f := colors f) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [color_total] at h
    dsimp [R]; omega
  have hb : Balanced f ↔ colors f = (fun _ => n) := by
    unfold Balanced colors
    simp only [funext_iff, Finset.sum_apply, rowContent, card_filter, Fintype.sum_prod_type]
  rw [hb]
  change colors f 1 + R*(colors f 2 + R*colors f 3) = n+R*(n+R*n) ↔ _
  constructor
  · intro h
    have h1 := congrArg (· % R) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt hn] at h1
    rw [h1] at h
    have hi := Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel h)
    have h2 := congrArg (· % R) hi
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt hn] at h2
    rw [h2] at hi
    have h3 := Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel hi)
    have total := color_total f
    rw [Fin.sum_univ_four, h1, h2, h3] at total
    funext j
    fin_cases j <;> dsimp <;> omega
  · intro he
    rw [he]

private def weightHom (R B : ℕ) : Multiplicative ColorContent →* ℕ where
  toFun c := B^(encode R c.toAdd)
  map_one' := by simp [encode]
  map_mul' c d := by
    change B^((c.toAdd 1+d.toAdd 1) + R*((c.toAdd 2+d.toAdd 2)+R*(c.toAdd 3+d.toAdd 3))) =
      B^(encode R c.toAdd) * B^(encode R d.toAdd)
    rw [← pow_add]
    congr 1
    unfold encode
    ring

private noncomputable def specialize (R B : ℕ) : ContentPolynomial →ₐ[ℕ] ℕ :=
  AddMonoidAlgebra.lift ℕ ℕ ColorContent (weightHom R B)

private theorem specialize_single (R B : ℕ) (c : ColorContent) :
    specialize R B (AddMonoidAlgebra.single c 1) = B^(encode R c) := by
  simp [specialize, AddMonoidAlgebra.lift_single, weightHom]

private theorem packed_four {n : ℕ} (R B : ℕ) :
    (specialize R B (rowPolynomial n))^4 =
      ∑ f ∈ univ.filter (fun f : Arr n => RowsProper f), B^(encode R (colors f)) := by
  classical
  rw [← map_pow, rowPolynomial, sum_pow', map_sum]
  simp only [AddMonoidAlgebra.prod_single, prod_const_one, specialize_single, colors]
  congr 1
  ext f
  simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
  rfl

private def radix (n : ℕ) := 4*n+1
private def bits (n : ℕ) := 8*n+1
private def base (n : ℕ) := 2^(bits n)

private theorem extracted_count (n : ℕ) :
    ((specialize (radix n) (base n) (rowPolynomial n))^4) /
      (base n)^(target (radix n) n) % base n = labelledCount n := by
  classical
  rw [packed_four, digit_count]
  · unfold labelledCount
    congr 1
    ext x
    simp [radix, code_balanced]
  · exact Nat.one_lt_pow (by simp [bits]) (by decide)
  · apply (card_filter_le _ _).trans_lt
    simp only [card_univ, Arr, Fintype.card_pi, Fintype.card_fin, prod_const]
    change (4^n)^4 < 2^(8*n+1)
    calc (4^n)^4 = 2^(8*n) := by rw [show 4=2^2 by decide, ← pow_mul, ← pow_mul]; congr 1; ring
         _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

private def exponent (R : ℕ) (v : Fin 4) := encode R (fun j => if v = j then 1 else 0)

private def headValues (n : ℕ) : ℕ → Vector ℕ 4
  | 0 => Vector.ofFn (fun v : Fin 4 => 1 <<< (bits n * exponent (radix n) v))
  | k+1 =>
    let prev := headValues n k
    Vector.ofFn (fun v : Fin 4 =>
      (∑ j ∈ univ.erase v, prev[j.val]) <<< (bits n * exponent (radix n) v))

private theorem specialize_variable (n : ℕ) (v : Fin 4) :
    specialize (radix n) (base n) (colorVariable v) =
      2^(bits n * exponent (radix n) v) := by
  rw [colorVariable, specialize_single]
  simp [base, exponent, pow_mul]

private theorem headValues_spec (n k : ℕ) (v : Fin 4) :
    specialize (radix n) (base n) (headPolynomial k v) = (headValues n k)[v.val] := by
  induction k generalizing v with
  | zero => simp [headValues, headPolynomial_zero, specialize_variable, Nat.shiftLeft_eq]
  | succ k ih =>
    simp only [headPolynomial_succ, map_mul, map_sum, specialize_variable, ih, headValues,
      Vector.getElem_ofFn, Nat.shiftLeft_eq]
    exact Nat.mul_comm _ _

/-- Packed binary result for a positive width. Four large integers track
the possible first colors; a single binary digit block of the fourth power
counts the arrays with the prescribed total contents. -/
def labelledPacked (n : ℕ) : ℕ :=
  let v := headValues n (n-1)
  let row := ∑ i : Fin 4, v[i.val]
  (row^4 >>> (bits n * target (radix n) n)) % base n

theorem labelledPacked_spec (n : ℕ) (hn : 0 < n) : labelledPacked n = labelledCount n := by
  rw [← extracted_count]
  unfold labelledPacked
  dsimp only
  rw [Nat.shiftRight_eq_div_pow]
  have hr : specialize (radix n) (base n) (rowPolynomial n) =
      ∑ i : Fin 4, (headValues n (n-1))[i.val] := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [sum_headPolynomial, map_sum]
    simp [headValues_spec]
  rw [hr]
  simp [base, pow_mul]

end P10_A264947.Packed
