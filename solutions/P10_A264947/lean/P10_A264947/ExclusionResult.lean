import P10_A264947.ExclusionMinorRank
import P10_A264947.Exclusion36_37
import P10_A264947.Exclusion37_36
import P10_A264947.ExclusionSamples
import P10_A264947.ExclusionSound

namespace P10_A264947

/-- The independently checked modular determinant excludes the 36/37 box
when the literal counts satisfy the archived order-41 operator. -/
theorem no_recurrence_36_37_of_countRecurrence (h : Actual41.CountRecurrence) :
    ¬ HasRecurrence 36 37 :=
  Exclusion.no_recurrence_of_nonsingular 36 37
    (fun k hk => Exclusion.term_agrees_of_countRecurrence h k (by omega))
    Exclusion.determinant_36_37

theorem no_recurrence_37_36_of_countRecurrence (h : Actual41.CountRecurrence) :
    ¬ HasRecurrence 37 36 :=
  Exclusion.no_recurrence_of_nonsingular 37 36
    (fun k hk => Exclusion.term_agrees_of_countRecurrence h k (by omega))
    Exclusion.determinant_37_36

/-- Full modular rank excludes every rational recurrence in the given box.
All sampled residues through its last column are forced by the order-41
recurrence and the literal initial counts. -/
theorem exclusion_sound_of_countRecurrence (h : Actual41.CountRecurrence) (r d : ℕ)
    (hsize : (r+1)*(d+1)+r ≤ 1480)
    (hrank : Checks.minorRank r d=(r+1)*(d+1)) : ¬HasRecurrence r d :=
  Exclusion.no_recurrence_of_nonsingular r d
    (fun k hk => Exclusion.term_agrees_of_countRecurrence h k (by omega))
    ((Exclusion.minorRank_full_iff r d).mp hrank)

end P10_A264947
