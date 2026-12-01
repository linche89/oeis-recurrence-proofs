import P04_A172572.SuperCongruence

/-!
# OEIS A172572 — Koutschan's recurrence and Bala's supercongruences

Root module of the library `P04_A172572`.  See `paper/main.pdf` and `lean/AUDIT.md`.

* `P04_A172572.a` — the literal count of `3n × 6` binary arrays with row sums 2, column sums `n`.
* `P04_A172572.recurrence` — Koutschan's order-3, degree-9 recurrence, all `n ≥ 0` (Theorem 1).
* `P04_A172572.bala_one`, `P04_A172572.bala_two` — Bala's supercongruences (Theorem 2).
* `P04_A172572.bala_checked` — Theorem 2 for all instances `n p^r ≤ 60`, checked separately on the executable recurrence.

The general proof combines multinomial valuations, factorial unit blocks and scaled edge vectors.
-/

namespace P04_A172572

/-- Theorem 1 (paper). -/
alias main_recurrence := recurrence

/-- Theorem 2 (paper), both parts. -/
theorem main_supercongruence (p n r : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ((p : ℤ) ^ (2 * r)) ∣ (a (n * p ^ r) : ℤ) - a (n * p ^ (r - 1)) ∧ ((p : ℤ) ^ 2) ∣ (a p : ℤ) - 90 :=
  ⟨bala_two p n r hp hn hr, bala_one p hp⟩

/-- The first eleven terms, computed by the recurrence (`aRec`); they agree with the OEIS data. -/
theorem first_values :
    (List.range 11).map aRec = [1, 90, 67950, 90291600, 154700988750, 306407299538340,
      666569141498660400, 1548539246648239560000, 3776577900841430197548750,
      9561215418596022668009737500, 24935177268489106332174087326700] := by
  native_decide

end P04_A172572
