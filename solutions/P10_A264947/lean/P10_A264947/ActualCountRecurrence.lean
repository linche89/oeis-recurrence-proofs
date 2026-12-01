import P10_A264947.Actual41FinalCheck
import P10_A264947.Type31VerifiedPeriod

namespace P10_A264947.Actual41

/-- For every positive index, the coefficients in the published order-41
table annihilate the number of balanced arrays in the original definition. -/
theorem actual_count_recurrence : CountRecurrence :=
  countRecurrence_of_final_check CompactEuler.precision31 13 CompactEuler.trace31

/-- The independently verified initial window also covers index zero. -/
theorem actual_count_recurrence_all (n : ℕ) : residual (fun k => (a k : ℤ)) n = 0 := by
  cases n with
  | zero => exact literal_initial_residual 0 (by decide)
  | succ k => exact actual_count_recurrence (k+1) (by omega)

end P10_A264947.Actual41
