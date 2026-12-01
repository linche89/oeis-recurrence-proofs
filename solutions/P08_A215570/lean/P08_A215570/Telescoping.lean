import P08_A215570.Defs

namespace P08

open Finset

set_option maxRecDepth 12000

/-- Factorials in `T` use natural subtraction, so the summation support must be
enforced explicitly before shifting or extending a sum. -/
def supportedT (α : ℚ) (n j : ℕ) : ℚ := if 2 * j ≤ n then T α n j else 0

private def falling (x : ℚ) (k : ℕ) : ℚ := ∏ i ∈ range k, (x - i)

private lemma falling_succ_left (x : ℚ) (k : ℕ) :
    falling (x + 1) (k + 1) = (x + 1) * falling x k := by
  simp [falling, prod_range_succ', mul_comm]

private lemma falling_succ_right (x : ℚ) (k : ℕ) :
    falling x (k + 1) = falling x k * (x - k) := prod_range_succ _ _

private lemma gbin_shift_left (x : ℚ) (k : ℕ) :
    x * gbin (x - 1) k = (x - k) * gbin x k := by
  have h := falling_succ_left (x - 1) k
  rw [sub_add_cancel, falling_succ_right] at h
  change x * (falling (x - 1) k / _) = (x - k) * (falling x k / _)
  rw [← mul_div_assoc, ← mul_div_assoc, ← h, mul_comm (falling x k)]

private lemma gbin_shift_up (x : ℚ) (k : ℕ) :
    (k + 1 : ℕ) * (x - k + 1) * gbin (x + 2) (k + 1) =
      (x + 2) * (x + 1) * gbin x k := by
  have h := gbin_shift_left (x + 1) k
  rw [add_sub_cancel_right] at h
  change _ * _ * (falling (x + 2) (k + 1) / _) = _ * (falling x k / _)
  rw [show x + 2 = x + 1 + 1 by ring, falling_succ_left, Nat.factorial_succ, Nat.cast_mul]
  change (x + 1) * (falling x k / _) = _ * (falling (x + 1) k / _) at h
  field_simp at h ⊢
  linear_combination -(x + 2) * h

/-- Inverse of the paper's vertical shift quotient. All its denominator
factors are positive when `0 ≤ α` and `j < n`, including along the support edge. -/
def downRatio (α n j : ℚ) : ℚ :=
  3 * (3*n+2) * (3*n+4) * (n-2*j+1) * (n+α-j) /
    (4 * (n+2) * (2*n-2*j+1) * (2*n+α-j+1) * (2*n+α-j+2))

lemma supportedT_down (α : ℚ) (ha : 0 ≤ α) (n j : ℕ) (hj : j < n) :
    supportedT α n j = downRatio α n j * supportedT α (n+1) j := by
  by_cases hs : 2*j ≤ n
  · have hs' : 2*j ≤ n+1 := by omega
    rw [supportedT, if_pos hs, supportedT, if_pos hs']
    have hjq : (j : ℚ) < n := by exact_mod_cast hj
    have hsq : 2*(j : ℚ) ≤ n := by exact_mod_cast hs
    let x : ℚ := 2*n + α - j
    have hx : 0 < x - (n + 1 : ℕ) + 1 := by dsimp [x]; push_cast; linarith
    have hg := gbin_shift_up x (n+1)
    have hu : gbin (x+2) (n+1+1) = (x+2)*(x+1)*gbin x (n+1) /
        ((n+1+1 : ℕ) * (x - (n+1 : ℕ) + 1)) := by
      apply (eq_div_iff (by positivity)).2
      rw [mul_comm]
      exact hg
    have hf2 : 2*(n+1)-2*j = (2*n-2*j)+1+1 := by omega
    have hf3 : 3*(n+1)+1 = (3*n+1)+1+1+1 := by omega
    have hfj : n+1-j = (n-j)+1 := by omega
    have hfjj : n+1-2*j = (n-2*j)+1 := by omega
    unfold downRatio T
    rw [show 2*((n+1 : ℕ) : ℚ)+α-j = x+2 by dsimp [x]; push_cast; ring,
      hu, hf2, hf3, hfj, hfjj]
    change _ * gbin x (n+1) = _
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    push_cast [Nat.sub_le, hs, show j ≤ n by omega, show 2*j ≤ 2*n by omega]
    dsimp [x]
    field_simp (disch := first | positivity | linarith)
    ring
  · by_cases he : 2*j = n+1
    · have hz : (n : ℚ)-2*j+1 = 0 := by exact_mod_cast (show (n : ℤ)-2*j+1=0 by omega)
      simp [supportedT, hs, downRatio, hz]
    · simp [supportedT, hs, show ¬ 2*j ≤ n+1 by omega]

def rightRatio (α n j : ℚ) : ℚ :=
  -(n-2*j) * (n-2*j-1) * (n+α-j-1) /
    (2*(j+1)*(2*n-2*j-1)*(2*n+α-j))

lemma supportedT_right (α : ℚ) (ha : 0 ≤ α) (n j : ℕ) (hj : j < n) :
    supportedT α n (j+1) = rightRatio α n j * supportedT α n j := by
  by_cases hs : 2*(j+1) ≤ n
  · have hs' : 2*j ≤ n := by omega
    rw [supportedT, if_pos hs, supportedT, if_pos hs']
    have hjq : (j : ℚ) < n := by exact_mod_cast hj
    have hsq : 2*((j : ℚ)+1) ≤ n := by exact_mod_cast hs
    let x : ℚ := 2*n + α - j
    have hx : 0 < x := by dsimp [x]; linarith
    have hu : gbin (x-1) (n+1) = (x-(n+1 : ℕ)) * gbin x (n+1) / x := by
      apply (eq_div_iff hx.ne').2
      rw [mul_comm]
      exact gbin_shift_left _ _
    have hf2 : 2*n-2*j = (2*n-2*(j+1))+1+1 := by omega
    have hfj : n-j = (n-(j+1))+1 := by omega
    have hfjj : n-2*j = (n-2*(j+1))+1+1 := by omega
    unfold rightRatio T
    rw [show 2*(n : ℚ)+α-((j+1 : ℕ) : ℚ) = x-1 by dsimp [x]; push_cast; ring, hu,
      hf2, hfj, hfjj]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    push_cast [show 2*(j+1) ≤ 2*n by omega, show j+1 ≤ n by omega, hs]
    dsimp [x]
    field_simp (disch := first | positivity | linarith)
    ring
  · rw [supportedT, if_neg hs]
    by_cases hs' : 2*j ≤ n
    · have he : n = 2*j ∨ n = 2*j+1 := by omega
      rcases he with rfl | rfl <;> simp [rightRatio]
    · simp [supportedT, hs']

lemma sigma_eq_sum_supportedT (α : ℚ) (n m : ℕ) (hm : n / 2 < m) :
    sigma α n = ∑ j ∈ range m, supportedT α n j := by
  unfold sigma
  calc
    _ = ∑ j ∈ range (n / 2 + 1), supportedT α n j := by
      refine sum_congr rfl (fun j hj => ?_)
      rw [mem_range] at hj
      simp [supportedT, show 2 * j ≤ n by omega]
    _ = _ := by
      refine sum_subset (range_mono (by omega)) (fun j _ hj => ?_)
      rw [mem_range] at hj
      simp [supportedT, show ¬ 2 * j ≤ n by omega]

/-- A local difference suffices for the recurrence, including the two endpoints.
The factor `j` kills the lower boundary; the support of the largest shift kills
the upper boundary. The multiplier `q` may depend on `n`. -/
theorem normRec_sigma_of_difference (α : ℚ) (n : ℕ) (q : ℕ → ℚ)
    (h : ∀ j ≤ (n + 3) / 2,
      ∑ k ∈ range 4, p k n * supportedT α (n + k) j =
        (j + 1 : ℕ) * q (j + 1) * supportedT α (n + 3) (j + 1) -
        j * q j * supportedT α (n + 3) j) :
    normRec (sigma α) n = 0 := by
  let m := (n + 3) / 2 + 1
  let G (j : ℕ) := j * q j * supportedT α (n + 3) j
  have hG : ∑ j ∈ range m, (G (j + 1) - G j) = G m - G 0 := by
    exact sum_range_sub G m
  unfold normRec
  calc
    _ = ∑ k ∈ range 4, ∑ j ∈ range m, p k n * supportedT α (n + k) j := by
      refine sum_congr rfl (fun k hk => ?_)
      rw [mem_range] at hk
      rw [sigma_eq_sum_supportedT α (n + k) m (by dsimp [m]; omega), mul_sum]
    _ = ∑ j ∈ range m, (G (j + 1) - G j) := by
      rw [sum_comm]
      exact sum_congr rfl (fun j hj => h j (by simpa [m] using hj))
    _ = 0 := by
      rw [hG]
      have he : ¬ 2 * m ≤ n + 3 := by dsimp [m]; omega
      simp [G, supportedT, he]

/-- The certificate identity normalized by the top shift. This form is defined
even at those boundary indices where the forward shift quotient has a pole. -/
def CertificateAt (α n j : ℚ) (q : ℚ → ℚ) : Prop :=
  p 0 n * downRatio α n j * downRatio α (n+1) j * downRatio α (n+2) j +
  p 1 n * downRatio α (n+1) j * downRatio α (n+2) j +
  p 2 n * downRatio α (n+2) j + p 3 n =
    (j+1) * q (j+1) * rightRatio α (n+3) j - j * q j

theorem normRec_sigma_of_certificate (α : ℚ) (ha : 0 ≤ α) (n : ℕ) (hn : 4 ≤ n)
    (q : ℚ → ℚ) (h : ∀ j : ℕ, j ≤ (n+3)/2 → CertificateAt α n j q) :
    normRec (sigma α) n = 0 := by
  apply normRec_sigma_of_difference α n (fun j => q j)
  intro j hj
  have h0 := supportedT_down α ha n j (by omega)
  have h1 := supportedT_down α ha (n+1) j (by omega)
  have h2 := supportedT_down α ha (n+2) j (by omega)
  have h3 := supportedT_right α ha (n+3) j (by omega)
  have hc := h j hj
  unfold CertificateAt at hc
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.add_zero]
  rw [h0, h1, h2, h3]
  push_cast
  linear_combination supportedT α (n+3) j * hc

end P08
