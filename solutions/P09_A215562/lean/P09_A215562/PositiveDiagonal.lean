import P09_A215562.DiagonalTerms
import P09_A215562.DiagonalSum

namespace P09.WalkKernel
open Finset PowerSeries

private abbrev S := PowerSeries WalkWeights

private theorem selected_count (n : ℕ) (hn : 0<n) :
    (∑ K ∈ range (4*n), ∑ j ∈ range (K+2), ∑ k ∈ range (j+1),
      if 2*(k/2)=k ∧ K+1-j+2*(j-k)+3*(k/2)=n then selected n K j k else 0) = posA n := by
  rw [reindex_positive n hn]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  by_cases h : 3*s+2*t ≤ n
  · rw [if_pos h, if_pos h]
    let N := n-s-t
    have hN : 0<N := by dsimp [N]; omega
    have hK : n-s-t-1+1=N := by dsimp [N]; omega
    have h1 : N-(2*s+t) = n-3*s-2*t := by dsimp [N];omega
    have h2 : 2*(n-3*s-2*t)+3*(2*s+t) = 2*n-t := by omega
    have hf := diagonal_factor n s t hn h
    unfold selected
    rw [hK, h1, h2, show 2*s/2=s by omega]
    have hc : ((n-s-t-1:ℕ):ℚ)+1 = (N:ℚ) := by exact_mod_cast hK
    rw [hc]
    change _ = rFactor n s t * _
    have w : ((N.choose (2*s+t):ℚ) * ((2*s+t).choose (2*s):ℚ) * ((2*s).choose s:ℚ))/N =
          rFactor n s t := by
      rw [← hf]; dsimp [N]; ring
    rw [w]
    congr 1
    apply sum_congr rfl
    intro l hl
    unfold core
    have e : n-s-t-1-l+1 = n-s-t-l := by have := mem_range.mp hl;dsimp [N] at *;omega
    rw [e]
  · rw [if_neg h, if_neg h]

/-- Combine the marked diagonal, the inner inversion formula, and the finite
binomial sums. The series coefficient in the hypothesis is the coefficient
computed by the second inversion, before the four weight variables are read. -/
theorem ballot_of_inner (n : ℕ) (hn : 0<n)
    (hI : coeff (4*n) (phi^(4*n+1)) =
      coeff (4*n) ((1+qMark)^(4*n+1)) + ∑ K ∈ range (4*n), coeff (4*n)
        ((1/((K:ℚ)+1):ℚ) • coeff K (derivative S (innerH (4*n+1)) * innerG^(K+1)))) :
    (a n : ℚ) = posA n := by
  let v := P08.MarkedDiagonal.exp4 n n n n
  have hv : Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n) = v := by
    ext i; fin_cases i <;> simp [v,P08.MarkedDiagonal.exp4]
  have hb := ballot_lagrange_diagonal n
  rw [hv] at hb
  let lead := ((4*n+1:ℕ):ℚ)
  have hd := congrArg (MvPolynomial.coeff v) hI
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum] at hd
  change delta n (phi^(4*n+1)) = delta n ((1+qMark)^(4*n+1)) +
    ∑ K ∈ range (4*n), delta n ((1/((K:ℚ)+1):ℚ) • _) at hd
  rw [pure_diag n hn, zero_add] at hd
  change ((4*n:ℕ)+1:ℚ)*(a n:ℚ) = delta n (phi^(4*n+1)) at hb
  have e : lead * (a n:ℚ) = lead * posA n := by
    calc
      lead * (a n:ℚ) = delta n (phi^(4*n+1)) := by simpa only [lead,Nat.cast_add,Nat.cast_one] using hb
      _ = _ := hd
      _ = lead * _ := by
        rw [← selected_count n hn, mul_sum]
        refine sum_congr rfl fun K _ => ?_
        rw [Algebra.smul_def, mul_comm (algebraMap ℚ S _), delta_mul_rat, mul_comm]
        exact diag_inner_sum n K
  exact mul_left_cancel₀ (show lead ≠ 0 by dsimp [lead];positivity) e

end P09.WalkKernel
