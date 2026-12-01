import P09_A215562.InnerExpansion
import P09_A215562.MarkedDiagonal

namespace P09.WalkKernel
open Finset PowerSeries

private abbrev S := PowerSeries WalkWeights

/-- Scalar left after the diagonal conditions have selected the two equal
multiplicities from the expansion of h. -/
noncomputable def selected (n K j k : ℕ) : ℚ :=
  ((K+1).choose j : ℚ) * (j.choose k : ℚ) * (k.choose (k/2) : ℚ) /
      ((K:ℚ)+1) *
    ∑ l ∈ range (K+1), Bnl n l * core (K+1-j) (2*(K+1-j)+3*j) (K-l)

private theorem diag_inner (n K j k l : ℕ) (hj : j ≤ K+1) (hk : k ≤ j) (hl : l ≤ K) :
    delta n (innerTerm (4*n) K j k l) =
      ((4*n+1:ℕ):ℚ) * ((K+1).choose j:ℚ) * (j.choose k:ℚ) *
      core (K+1-j) (2*(K+1-j)+3*j) (K-l) *
      (if 2*(k/2)=k ∧ K+1-j+2*(j-k)+3*(k/2)=n then (k.choose (k/2):ℚ)*Bnl n l else 0) := by
  let N := K+1
  let r := N-j
  let t := j-k
  let F := xMark^(r+2*t)*hMark^k*qMark^(t+(K-l))*(1+qMark)^(4*n+1)*
    (1-qMark)^(2*(l+1))*(invOfUnit (1-qMark) 1)^(4*r+8*t+6*k)
  have d := delta_term n N r t k l (by dsimp [r,t,N];omega) (by dsimp [N];omega)
  change ((4*n).choose l:ℚ) * delta n F = _ at d
  rw [← d]
  let u : ℚ := ((4*n+1:ℕ):ℚ) * (N.choose j:ℚ) * (j.choose k:ℚ) * core r (2*r+3*j) (K-l)
  have he : innerTerm (4*n) K j k l = (F*((4*n).choose l:S))*algebraMap ℚ S u := by
    dsimp [innerTerm,F,u,r,t,N]
    rw [map_mul,map_mul,map_mul]
    simp only [map_natCast]
    ring
  rw [he, delta_mul_rat, delta_mul_nat]
  dsimp [u,r,t,N]
  ring

/-- The constant term of the inner inversion has no positive four-letter diagonal. -/
theorem pure_diag (n : ℕ) (hn : 0<n) : delta n ((1+qMark)^(4*n+1)) = 0 := by
  have h := delta_sparse n 0 0 0 ((1+X)^(4*n+1))
  simp only [pow_zero, one_mul, axis_X, map_pow, map_add, map_one] at h
  simpa [hn.ne', Ne.symm hn.ne'] using h

theorem diag_inner_sum (n K : ℕ) :
    (1/((K:ℚ)+1)) * delta n (coeff K (derivative S (innerH (4*n+1)) * innerG^(K+1))) =
      ((4*n+1:ℕ):ℚ) * ∑ j ∈ range (K+2), ∑ k ∈ range (j+1),
        if 2*(k/2)=k ∧ K+1-j+2*(j-k)+3*(k/2)=n then selected n K j k else 0 := by
  rw [inner_coeff]
  simp only [delta_sum, mul_sum]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have h1 := mem_range.mp hj
  have h2 := mem_range.mp hk
  by_cases ok : 2*(k/2)=k ∧ K+1-j+2*(j-k)+3*(k/2)=n
  · rw [if_pos ok]
    unfold selected
    rw [← mul_assoc, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [diag_inner n K j k l (by omega) (by omega) (by have := mem_range.mp hl;omega), if_pos ok]
    ring
  · simp only [if_neg ok,mul_zero]
    apply sum_eq_zero
    intro l hl
    rw [diag_inner n K j k l (by omega) (by omega) (by have := mem_range.mp hl;omega),if_neg ok]
    ring

end P09.WalkKernel
