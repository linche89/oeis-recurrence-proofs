import P08_A215570.MarkedDiagonal
import P08_A215570.Mobius
import P08_A215570.LegendreSum
import P08_A215570.Certificate
import P08_A215570.KernelCertificate
import P08_A215570.Numerics

/-!
# A215570: the main theorem, assembled from named steps

```
a n  =  posA n            -- bridge_kernel_lagrange      (marked walks and Lagrange inversion)
posA n = closedA n        -- legendre_residue            (formal series coefficients)
closedA = F · u
normRec σ_α n = 0, n ≥ 4  -- creative_telescoping (top-shift certificates)
normRec u n = 0, n < 4    -- kernel reduction
rawRec closedA n = K(n) · normRec u n      -- proved here (factorial algebra + ring)
```
-/

namespace P08

open Finset

/-! ## Positive formula (paper, formula (5)) -/

theorem posA_eq_closedA_small :
    (List.range 51).all (fun n => posA n == closedA n) = true := by native_decide

/-! ## Counting and residue bridges -/

/-- Removing the flat steps and extracting the four marked path weights gives
the positive finite sum for the original OEIS count. -/
theorem bridge_kernel_lagrange (n : ℕ) : (a n : ℚ) = posA n := ballot_eq_posA n

/-- The linear fractional substitution and the two Legendre expansions convert the
positive sum to the difference of the two hypergeometric sums for every width. -/
theorem legendre_residue (n : ℕ) : posA n = closedA n := by
  cases n with
  | zero => norm_num [posA, closedA, F, u, sigma, T, gbin]
  | succ n => exact (posA_mobius (Nat.succ_pos n)).trans (mobius_eq_closedA _)

/-- **Creative telescoping with boundaries** (paper §5–§6). The stronger
`normRec_sigma_certified` proves the recurrence using the two polynomial
certificates normalized at the top shift. At that shift the full finite support
is available and both boundary terms vanish. The hypotheses retain the
original interface with the forward-shift certificates in (8). -/
theorem creative_telescoping
    (_hZ : ∀ n j : ℚ, certZero n j = 0) (_hH : ∀ n j : ℚ, certHalf n j = 0) :
    ∀ n : ℕ, 4 ≤ n → normRec (sigma 0) n = 0 ∧ normRec (sigma (1 / 2)) n = 0 := by
  exact normRec_sigma_certified

theorem normRec_sigma_numeric :
    (List.range 60).all (fun n => n < 4 ||
      (normRec (sigma 0) n == 0 && normRec (sigma (1 / 2)) n == 0)) = true := by
  native_decide

/-! ## Proved steps -/

theorem normRec_u (n : ℕ) : normRec u n = 0 := by
  rcases lt_or_ge n 4 with h | h
  · have hs := normRec_u_small
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hs
    exact hs n h
  · obtain ⟨h0, h1⟩ := creative_telescoping certZero_eq_zero certHalf_eq_zero n h
    have : normRec u n = normRec (sigma (1 / 2)) n - normRec (sigma 0) n := by
      simp only [normRec, u, ← Finset.sum_sub_distrib, mul_sub]
    rw [this, h0, h1, sub_zero]

lemma fact_add (b m : ℕ) :
    ((b + m).factorial : ℚ) = (b.factorial : ℚ) * ∏ t ∈ range m, ((b : ℚ) + t + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    push_cast; ring

/-- The constant relating the raw and the normalised operator. -/
def K (n : ℕ) : ℚ :=
  F n * (125 * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) * (5 * n + 6) * (5 * n + 7) *
      (5 * n + 8) * (5 * n + 9) * (5 * n + 11) * (5 * n + 12) * (5 * n + 13) * (5 * n + 14)) /
    (((n : ℚ) + 1) * ((n : ℚ) + 2))

lemma F_shift (n k : ℕ) :
    F (n + k) = F n * (∏ t ∈ range (5 * k), ((5 * n : ℕ) + (t : ℚ) + 1)) /
      ((∏ t ∈ range k, ((n : ℚ) + t + 1)) ^ 3 * (∏ t ∈ range k, (((n + 1 : ℕ) : ℚ) + t + 1)) ^ 2) := by
  have h1 : 5 * (n + k) = 5 * n + 5 * k := by ring
  have h2 : n + k + 1 = (n + 1) + k := by ring
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn1 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
  unfold F
  rw [h1, h2, fact_add (5 * n) (5 * k), fact_add n k, fact_add (n + 1) k]
  have hp1 : (∏ t ∈ range k, ((n : ℚ) + t + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun t _ => by positivity)
  have hp2 : (∏ t ∈ range k, (((n + 1 : ℕ) : ℚ) + t + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun t _ => by positivity)
  field_simp

lemma conv (n : ℕ) (k : ℕ) (hk : k < 4) : c k n * F (n + k) = K n * p k n := by
  have hF : F n ≠ 0 := by unfold F; positivity
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℚ) + 2) ≠ 0 := by positivity
  rw [F_shift]
  interval_cases k <;>
  · simp only [Finset.prod_range_succ, Finset.prod_range_zero, c, p, K]
    push_cast
    field_simp
    ring

theorem rawRec_closedA (n : ℕ) : rawRec closedA n = K n * normRec u n := by
  simp only [rawRec, normRec, closedA, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [← mul_assoc, conv n k hk]; ring

/-- The order-three recurrence for the explicit two-sum formula, for every index. -/
theorem rawRec_closedA_eq_zero (n : ℕ) : rawRec closedA n = 0 := by
  rw [rawRec_closedA, normRec_u, mul_zero]

/-- **Main theorem** (Kauers–Koutschan Conjecture 15 for A215570): for every `n ≥ 0`,
`Σ_{k=0}^{3} c_k(n) a(n+k) = 0` with the order-3, degree-15 coefficients `c_k`. -/
theorem main (n : ℕ) : rawRec (fun m => (a m : ℚ)) n = 0 := by
  have : (fun m => (a m : ℚ)) = closedA := by
    funext m; rw [bridge_kernel_lagrange, legendre_residue]
  rw [this, rawRec_closedA_eq_zero]

end P08
