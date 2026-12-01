import P10_A264947.SpectralData

namespace P10_A264947.Actual41

private theorem eval_nonpos (x : ℤ) (hx : 0 ≤ x) (cs : List ℤ)
    (h : ∀ c ∈ cs, c < 0) : evalRow cs x ≤ 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact add_nonpos (h c (by simp)).le
      (mul_nonpos_of_nonneg_of_nonpos hx (ih (fun k hk => h k (by simp [hk]))))

private theorem regular (row : List ℤ) (b : ℕ)
    (hs : (translate b row).isEmpty = false ∧
      ((translate b row).all (· > 0) || (translate b row).all (· < 0)) = true)
    (small : ∀ n : Fin b, 4 ≤ n.val → evalRow row n.val ≠ 0)
    (n : ℕ) (hn : 4 ≤ n) : evalRow row n ≠ 0 := by
  by_cases h : n < b
  · exact small ⟨n,h⟩ hn
  let x : ℤ := (n : ℤ)-b
  have hx : 0 ≤ x := by dsimp [x]; omega
  rw [show (n : ℤ) = x+b by dsimp [x]; ring, ← eval_translate]
  cases he : translate (b : ℤ) row with
  | nil => simp [he] at hs
  | cons c cs =>
    rw [he] at hs
    have hor : ((c::cs).all (· > 0)) = true ∨ ((c::cs).all (· < 0)) = true := by
      simpa only [Bool.or_eq_true] using hs.2
    rcases hor with hp|hm
    · have hp' : ∀ k ∈ c :: cs, 0 < k := by simpa using hp
      exact ne_of_gt (add_pos_of_pos_of_nonneg (hp' c (by simp)) (mul_nonneg hx
        (eval_nonneg x hx cs (fun k hk => hp' k (by simp [hk])))))
    · have hm' : ∀ k ∈ c :: cs, k < 0 := by simpa using hm
      exact ne_of_lt (add_neg_of_neg_of_nonpos (hm' c (by simp))
        (mul_nonpos_of_nonneg_of_nonpos hx (eval_nonpos x hx cs (fun k hk => hm' k (by simp [hk])))))

theorem head4 (n : ℕ) (hn : 4 ≤ n) : evalRow (Checks.rec4.getD 5 []) n ≠ 0 :=
  regular _ 4 (by native_decide) (by native_decide) n hn

theorem head22 (n : ℕ) (hn : 4 ≤ n) : evalRow (Checks.rec22.getD 12 []) n ≠ 0 :=
  regular _ 4 (by native_decide) (by native_decide) n hn

theorem head31 (n : ℕ) (hn : 4 ≤ n) : evalRow (compact31.getD 20 []) n ≠ 0 :=
  regular _ 100 (by native_decide) (by native_decide) n hn

theorem head211 (n : ℕ) (hn : 4 ≤ n) : evalRow (compact211.getD 20 []) n ≠ 0 :=
  regular _ 4 (by native_decide) (by native_decide) n hn

end P10_A264947.Actual41
