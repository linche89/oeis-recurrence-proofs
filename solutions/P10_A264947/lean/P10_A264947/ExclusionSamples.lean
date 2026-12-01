import P10_A264947.ExclusionWindows

namespace P10_A264947.Exclusion
open Actual41 Finset

/-- The stored residues are forced by the literal first 42 counts and the
expanded order-41 recurrence. All 1439 leading coefficients here are units
also after reducing modulo 65521. -/
theorem term_agrees_of_countRecurrence (hrec : CountRecurrence) (k : ℕ) (hk : k≤1480) :
    (a k : K) = term k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k<42
    · have h := start_values ⟨k,small⟩
      by_cases zero : k=0
      · subst k
        have he : (a 0 : ℤ)=prefixCounts[0]! := by native_decide
        change (prefixCounts[0]! : K)=term 0 at h
        rw [← he, Int.cast_natCast] at h
        exact h
      · rw [← literal_prefix52 k (by omega) (by omega), Int.cast_natCast] at h
        exact h
    · let n := k-41
      have hn : 1≤n := by dsimp [n]; omega
      obtain ⟨ht,hunit⟩ := table_windows ⟨n-1,by dsimp [n];omega⟩
      simp only [Nat.sub_add_cancel hn] at ht hunit
      have hreal := congrArg (Int.castRingHom K) (hrec n hn)
      unfold Actual41.residual at hreal
      simp only [map_list_sum, List.map_map, Function.comp_def, Int.coe_castRingHom,
        Int.cast_mul, Int.cast_natCast, Int.cast_zero] at hreal
      have he (m : ℕ) (f : ℕ → K) : ((List.range m).map f).sum = ∑ j ∈ range m, f j := by
        induction m with
        | zero => simp
        | succ m ih => simp [List.range_succ, sum_range_succ, ih]
      rw [he] at hreal
      simp_rw [ev_cast] at ht hunit
      rw [Fin.sum_univ_eq_sum_range (fun j => (evalRow (rows.getD j []) n : K)*term (n+j)) 42,
        sum_range_succ] at ht
      rw [sum_range_succ] at hreal
      have eq : (∑ j ∈ range 41, (evalRow (rows.getD j []) n : K)*(a (n+j):K)) =
          ∑ j ∈ range 41, (evalRow (rows.getD j []) n : K)*term (n+j) := by
        apply sum_congr rfl (fun j hj => ?_)
        rw [mem_range] at hj
        rw [ih (n+j) (by dsimp [n];omega) (by dsimp [n];omega)]
      rw [eq] at hreal
      have same : n+41=k := by dsimp [n];omega
      rw [same] at ht hreal
      change (evalRow (rows.getD 41 []) n : K) ≠ 0 at hunit
      apply mul_left_cancel₀ hunit
      linear_combination hreal - ht

end P10_A264947.Exclusion
