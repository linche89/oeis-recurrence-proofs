import P10_A264947.ExclusionCheck
import P10_A264947.ModularRank

namespace P10_A264947.Exclusion

/-- The executable public minor rank computes the mathematical column rank
of the archived sample matrix over Z/65521Z, for arbitrary box dimensions. -/
theorem minorRank_eq_rank (r d : ℕ) :
    Checks.minorRank r d=(asMatrix (sampleTable r d)).rank := by
  change ModularRank.rank prime ((r+1)*(d+1)) (sampleTable r d)=
    (ModularRank.matrix prime (sampleTable r d)).rank
  exact ModularRank.rank_eq prime _ _

theorem minorRank_full_iff (r d : ℕ) :
    Checks.minorRank r d=(r+1)*(d+1) ↔ (asMatrix (sampleTable r d)).det≠0 := by
  rw [minorRank_eq_rank]
  exact ⟨Pivot.det_ne_zero_of_rank _,fun h => by simpa using Matrix.rank_of_det_ne_zero h⟩

end P10_A264947.Exclusion
