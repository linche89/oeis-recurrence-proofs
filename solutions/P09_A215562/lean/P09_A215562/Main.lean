import P09_A215562.RowSeries
import P09_A215562.InnerInversion
import P09_A215562.PositiveDiagonal
import P09_A215562.Walk
import P09_A215562.Components
import P09_A215562.Numerics

/-!
# A215562: the main theorems, assembled from named steps

```
a n = posA n  (n ≥ 1)                -- bridge_kernel_lagrange   (proved from the weighted walk)
posA n = S n  (n ≥ 1)                -- collapse_single_sum      (proved by a finite coefficient identity)
S n = (4n)!/n!^4 · u n               -- proved (S_eq_u)
P s0 = 0, Q sh = 0  (n ≥ r+2)        -- creative_telescoping_*   (finite telescoping with checked certificates)
P s0 = 0, Q sh = 0  (n ≤ r+1)        -- native_decide (comp_small)
A_* P = B_* Q = C L, C(n) > 0        -- native_decide + proved transport (ore_step_*)
L u = 0  →  raw recurrence for a     -- proved (raw_of_norm), conversion by native_decide
```
-/

set_option maxHeartbeats 0

namespace P09

open Finset PolyCert

/-! ## Positive formula (8)–(9) -/

theorem posA_eq_S_small : (List.range 31).all (fun n => n == 0 || posA n == S n) = true := by
  native_decide

/-! ## Kernel and single-sum bridges -/

/-- The positive formula follows from the marked excursion equation and two
applications of formal Lagrange inversion. The diagonal extraction includes
every positive multiplicity. -/
theorem bridge_kernel_lagrange (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = posA n :=
  WalkKernel.ballot_of_inner n hn (WalkKernel.inner_inversion (4*n) (4*n+1))

/-- Euler's transformation and a finite constant-term computation collapse the
positive sum to the single sum for every positive index. -/
theorem collapse_single_sum (n : ℕ) (hn : 1 ≤ n) : posA n = S n :=
  row_collapse n hn

/-- **Creative telescoping, zero component** (paper §5).  From the certificate identities
(20)–(22) — supplied as hypotheses, all `native_decide`-checked in `Certificates.lean` —
sum the telescoping relation `G(n,l+1) - G(n,l) = Σ_j p_j(n) U_0(n+j,l)` over
`0 ≤ l ≤ n+2`; for `n ≥ 5` no denominator vanishes and both boundary terms are zero. -/
theorem creative_telescoping_zero
    (_h20 : ∀ n l : ℚ, Zero.D.eval n l *
      (Zero.op0.eval n * (Zero.cNum0.eval n l * Zero.cMul0.eval n l) +
       (Zero.op1.eval n * (Zero.cNum1.eval n l * Zero.cMul1.eval n l) +
       (Zero.op2.eval n * (Zero.cNum2.eval n l * Zero.cMul2.eval n l) +
       (Zero.op3.eval n * (Zero.cNum3.eval n l * Zero.cMul3.eval n l) + 0))))
      = Zero.N.eval n l * Zero.G.eval n l)
    (_h21 : ∀ n l : ℚ, Zero.rhoNum.eval n l * (Zero.D.eval n l * Zero.B.eval n (l + 1))
      = Zero.rhoDen.eval n l * (Zero.D.eval n (l + 1) * Zero.A.eval n l))
    (_h22 : ∀ n l : ℚ, Zero.A.eval n l * Zero.X.eval n (l + 1) - Zero.B.eval n l * Zero.X.eval n l
      = Zero.N.eval n l) :
    ∀ n : ℕ, 5 ≤ n → opApply Ore.Pz s0 n = 0 := by
  intro n hn
  exact Telescope.zero_component n hn _h22

/-- **Creative telescoping, half component** (paper §5); as above with `r = 4`, `n ≥ 6`. -/
theorem creative_telescoping_half
    (_h20 : ∀ n l : ℚ, Half.D.eval n l *
      (Half.op0.eval n * (Half.cNum0.eval n l * Half.cMul0.eval n l) +
       (Half.op1.eval n * (Half.cNum1.eval n l * Half.cMul1.eval n l) +
       (Half.op2.eval n * (Half.cNum2.eval n l * Half.cMul2.eval n l) +
       (Half.op3.eval n * (Half.cNum3.eval n l * Half.cMul3.eval n l) +
       (Half.op4.eval n * (Half.cNum4.eval n l * Half.cMul4.eval n l) + 0)))))
      = Half.N.eval n l * Half.G.eval n l)
    (_h21 : ∀ n l : ℚ, Half.rhoNum.eval n l * (Half.D.eval n l * Half.B.eval n (l + 1))
      = Half.rhoDen.eval n l * (Half.D.eval n (l + 1) * Half.A.eval n l))
    (_h22 : ∀ n l : ℚ, Half.A.eval n l * Half.X.eval n (l + 1) - Half.B.eval n l * Half.X.eval n l
      = Half.N.eval n l) :
    ∀ n : ℕ, 6 ≤ n → opApply Ore.Qh sh n = 0 := by
  intro n hn
  exact Telescope.half_component n hn _h22

/-! ## Proved steps -/

theorem comp_zero (n : ℕ) : opApply Ore.Pz s0 n = 0 := by
  rcases lt_or_ge n 5 with h | h
  · have hs := comp_small.1
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hs
    exact hs n h
  · exact creative_telescoping_zero zero_shift zero_ratio zero_gosper n h

theorem comp_half (n : ℕ) : opApply Ore.Qh sh n = 0 := by
  rcases lt_or_ge n 6 with h | h
  · have hs := comp_small.2
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hs
    exact hs n h
  · exact creative_telescoping_half half_shift half_ratio half_gosper n h

/-! ### Positivity of polynomials with positive coefficients -/

theorem P1.eval_nonneg_of_all_pos :
    ∀ (p : P1), p.all (fun c => decide (0 < c)) = true → ∀ x : ℚ, 0 ≤ x → 0 ≤ p.eval x
  | [], _, x, _ => by simp
  | c :: cs, h, x, hx => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have := P1.eval_nonneg_of_all_pos cs h.2 x hx
      simp only [P1.eval_cons]; nlinarith [h.1]

theorem P1.eval_pos_of_all_pos (c : ℚ) (cs : P1)
    (h : (c :: cs).all (fun c => decide (0 < c)) = true) (x : ℚ) (hx : 0 ≤ x) :
    0 < P1.eval (c :: cs) x := by
  have h' := h
  simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h'
  have := P1.eval_nonneg_of_all_pos cs h'.2 x hx
  simp only [P1.eval_cons]; nlinarith [h'.1]

theorem Cd_pos (x : ℚ) (hx : 0 ≤ x) : 0 < Ore.Cd.eval x := by
  have h := Ore.Cd_coeffs_pos
  cases hC : Ore.Cd with
  | nil => exact absurd hC (by native_decide)
  | cons c cs => rw [hC] at h; exact P1.eval_pos_of_all_pos c cs h x hx

/-! ### Transport of the Ore identity -/

theorem eval_foldr_add (L : List P1) (x : ℚ) :
    (L.foldr P1.add []).eval x = (L.map (fun p => p.eval x)).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp [P1.eval_add, ih]

theorem oreCoeff_eval (X Y : List P1) (k : ℕ) (x : ℚ) :
    (Ore.oreCoeff X Y k).eval x =
      ((List.range (k + 1)).map (fun i => (X.getD i []).eval x * (Y.getD (k - i) []).eval (x + i))).sum := by
  unfold Ore.oreCoeff
  rw [eval_foldr_add, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [P1.eval_mul, P1.eval_comp]

theorem ore_coeff_facts (k : ℕ) (hk : k < 8) (x : ℚ) :
    (Ore.oreCoeff Ore.Az Ore.Pz k).eval x = Ore.Cd.eval x * (Ore.Lc.getD k []).eval x ∧
    (Ore.oreCoeff Ore.Bh Ore.Qh k).eval x = Ore.Cd.eval x * (Ore.Lc.getD k []).eval x := by
  have h := Ore.checkAll_true
  unfold Ore.checkAll at h
  rw [List.all_eq_true] at h
  have hk' := h k (List.mem_range.mpr hk)
  rw [Bool.and_eq_true] at hk'
  have e1 := P1.eval_of_isZero _ hk'.1 x
  have e2 := P1.eval_of_isZero _ hk'.2 x
  rw [eval_sub1, P1.eval_mul] at e1 e2
  constructor <;> linarith

theorem ore_step_zero (n : ℕ) : Ore.Cd.eval (n : ℚ) * normRec s0 n = 0 := by
  have hP : ∀ i : ℕ, opApply Ore.Pz s0 (n + i) = 0 := fun i => comp_zero (n + i)
  have E := fun k (hk : k < 8) => (ore_coeff_facts k hk (n : ℚ)).1
  have e0 := E 0 (by norm_num); have e1 := E 1 (by norm_num); have e2 := E 2 (by norm_num)
  have e3 := E 3 (by norm_num); have e4 := E 4 (by norm_num); have e5 := E 5 (by norm_num)
  have e6 := E 6 (by norm_num); have e7 := E 7 (by norm_num)
  have h0 := hP 0; have h1 := hP 1; have h2 := hP 2; have h3 := hP 3; have h4 := hP 4
  simp only [oreCoeff_eval, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Ore.Az, Ore.Pz,
    Ore.Lc, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, P1.eval_nil] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [opApply, Ore.Pz, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero] at h0 h1 h2 h3 h4
  simp only [normRec, opApply, Ore.Lc, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero]
  push_cast at e0 e1 e2 e3 e4 e5 e6 e7 h0 h1 h2 h3 h4 ⊢
  simp only [add_assoc, Nat.reduceAdd] at e0 e1 e2 e3 e4 e5 e6 e7 h0 h1 h2 h3 h4 ⊢
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero] at e0 e1 e2 e3 e4 e5 e6 e7 h0 h1 h2 h3 h4 ⊢
  simp only [show ∀ (b : P1) (L : List P1), (b :: L).getD 0 [] = b from fun _ _ => rfl] at e0 e1 e2 e3 e4 e5 e6 e7 h0 h1 h2 h3 h4 ⊢
  linear_combination (Ore.Az0.eval (n : ℚ)) * h0 + (Ore.Az1.eval (n : ℚ)) * h1 +
    (Ore.Az2.eval (n : ℚ)) * h2 + (Ore.Az3.eval (n : ℚ)) * h3 + (Ore.Az4.eval (n : ℚ)) * h4
    - s0 n * e0 - s0 (n + 1) * e1 - s0 (n + 2) * e2 - s0 (n + 3) * e3 - s0 (n + 4) * e4
    - s0 (n + 5) * e5 - s0 (n + 6) * e6 - s0 (n + 7) * e7

theorem ore_step_half (n : ℕ) : Ore.Cd.eval (n : ℚ) * normRec sh n = 0 := by
  have hP : ∀ i : ℕ, opApply Ore.Qh sh (n + i) = 0 := fun i => comp_half (n + i)
  have E := fun k (hk : k < 8) => (ore_coeff_facts k hk (n : ℚ)).2
  have e0 := E 0 (by norm_num); have e1 := E 1 (by norm_num); have e2 := E 2 (by norm_num)
  have e3 := E 3 (by norm_num); have e4 := E 4 (by norm_num); have e5 := E 5 (by norm_num)
  have e6 := E 6 (by norm_num); have e7 := E 7 (by norm_num)
  have h0 := hP 0; have h1 := hP 1; have h2 := hP 2; have h3 := hP 3
  simp only [oreCoeff_eval, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Ore.Bh, Ore.Qh,
    Ore.Lc, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, P1.eval_nil] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [opApply, Ore.Qh, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero] at h0 h1 h2 h3
  simp only [normRec, opApply, Ore.Lc, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero]
  push_cast at e0 e1 e2 e3 e4 e5 e6 e7 h0 h1 h2 h3 ⊢
  simp only [add_assoc, Nat.reduceAdd] at e0 e1 e2 e3 e4 e5 e6 e7 h0 h1 h2 h3 ⊢
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero] at e0 e1 e2 e3 e4 e5 e6 e7 h0 h1 h2 h3 ⊢
  simp only [show ∀ (b : P1) (L : List P1), (b :: L).getD 0 [] = b from fun _ _ => rfl] at e0 e1 e2 e3 e4 e5 e6 e7 h0 h1 h2 h3 ⊢
  linear_combination (Ore.Bh0.eval (n : ℚ)) * h0 + (Ore.Bh1.eval (n : ℚ)) * h1 +
    (Ore.Bh2.eval (n : ℚ)) * h2 + (Ore.Bh3.eval (n : ℚ)) * h3
    - sh n * e0 - sh (n + 1) * e1 - sh (n + 2) * e2 - sh (n + 3) * e3 - sh (n + 4) * e4
    - sh (n + 5) * e5 - sh (n + 6) * e6 - sh (n + 7) * e7

/-- `L u = 0` for every `n ≥ 0` (the normalised order-7 recurrence). -/
theorem normRec_u (n : ℕ) : normRec u n = 0 := by
  have hC : Ore.Cd.eval (n : ℚ) ≠ 0 := (Cd_pos _ (Nat.cast_nonneg n)).ne'
  have h0 := ore_step_zero n
  have h1 := ore_step_half n
  have hz : normRec s0 n = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hC
    · exact h
  have hh : normRec sh n = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hC
    · exact h
  have : normRec u n = normRec sh n - normRec s0 n := by
    simp only [normRec, opApply, u, ← Finset.sum_sub_distrib, mul_sub]
  rw [this, hz, hh, sub_zero]

/-! ### From `S` to `u` and from `L` to the raw operator -/

theorem S_eq_u (n : ℕ) : S n = ((4 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 4 * u n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S, u, sh, s0]
  · have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    have hf4 : ((4 * n).factorial : ℚ) ≠ 0 := by positivity
    simp only [S, u, sh, s0, if_neg hn0, U, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    field_simp
    ring

/-- `a(m) = (4m)!/m!^4 · u(m)` for all `m` (uses Bridges 1–2 for `m ≥ 1`). -/
theorem a_eq_u (m : ℕ) : (a m : ℚ) = ((4 * m).factorial : ℚ) / (m.factorial : ℚ) ^ 4 * u m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [a_zero]; simp [u, sh, s0]
  · rw [bridge_kernel_lagrange m hm, collapse_single_sum m hm, S_eq_u]

lemma fact_add (b m : ℕ) :
    ((b + m).factorial : ℚ) = (b.factorial : ℚ) * ∏ t ∈ range m, ((b : ℚ) + t + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    push_cast; ring

theorem eval_prodLin (c : ℚ) (m : ℕ) (x : ℚ) :
    (Raw.prodLin c m).eval x = ∏ t ∈ range m, ((t : ℚ) + 1 + c * x) := by
  have key : ∀ (L : List P1) (q : P1),
      (L.foldr P1.mul q).eval x = (L.foldr P1.mul [1]).eval x * q.eval x := by
    intro L q
    induction L with
    | nil => simp
    | cons r L ihL => simp only [List.foldr_cons, P1.eval_mul, ihL]; ring
  unfold Raw.prodLin
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldr_append, Finset.prod_range_succ, ← ih, key]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, P1.eval_mul,
      P1.eval_cons, P1.eval_nil]
    ring

theorem Mden_pos (x : ℚ) (hx : 0 ≤ x) : 0 < Raw.Mden.eval x := by
  have h : Raw.Mden.all (fun c => decide (0 < c)) = true := by native_decide
  cases hM : Raw.Mden with
  | nil => exact absurd hM (by native_decide)
  | cons c cs => rw [hM] at h; exact P1.eval_pos_of_all_pos c cs h x hx

lemma alg_lemma (R F4 A4 Fn Q U MN MD LL : ℚ) (hQ : Q ≠ 0) (hF : Fn ≠ 0) (hM : MD ≠ 0)
    (hc : R * (A4 * MD) = MN * (LL * Q ^ 4)) :
    R * (F4 * A4 / (Fn * Q) ^ 4 * U) = F4 / Fn ^ 4 * (MN / MD) * (LL * U) := by
  field_simp
  linear_combination F4 * U * hc

theorem conv_fact (j : ℕ) (hj : j < 8) (x : ℚ) :
    (Raw.rc.getD j []).eval x * ((Raw.prodLin 4 (4 * j)).eval x * Raw.Mden.eval x) =
      Raw.Mnum.eval x * ((Ore.Lc.getD j []).eval x * ((Raw.prodLin 1 j).eval x) ^ 4) := by
  have h := Raw.convCheck_true
  unfold Raw.convCheck at h
  rw [List.all_eq_true] at h
  have e := P1.eval_of_isZero _ (h j (List.mem_range.mpr hj)) x
  simp only [eval_sub1, P1.eval_mul] at e
  linear_combination e

/-- The raw operator applied to `a` is a nonzero multiple of `L u`. -/
theorem rawRec_a (n : ℕ) :
    rawRec (fun m => (a m : ℚ)) n =
      ((4 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 4 * (Raw.Mnum.eval (n : ℚ) / Raw.Mden.eval (n : ℚ)) *
        normRec u n := by
  have hM : Raw.Mden.eval (n : ℚ) ≠ 0 := (Mden_pos _ (Nat.cast_nonneg n)).ne'
  have hlen1 : Raw.rc.length = 8 := by native_decide
  have hlen2 : Ore.Lc.length = 8 := by native_decide
  simp only [rawRec, normRec, opApply, hlen1, hlen2, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [a_eq_u]
  have hc := conv_fact j hj (n : ℚ)
  rw [eval_prodLin, eval_prodLin] at hc
  have h4 : 4 * (n + j) = 4 * n + 4 * j := by ring
  rw [h4, fact_add, fact_add]
  have hp1 : (∏ t ∈ range j, ((n : ℚ) + t + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun t _ => by positivity)
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have e1 : (∏ t ∈ range (4 * j), ((t : ℚ) + 1 + 4 * (n : ℚ))) =
      ∏ t ∈ range (4 * j), (((4 * n : ℕ) : ℚ) + t + 1) := by
    refine Finset.prod_congr rfl (fun t _ => ?_); push_cast; ring
  have e2 : (∏ t ∈ range j, ((t : ℚ) + 1 + 1 * (n : ℚ))) = ∏ t ∈ range j, ((n : ℚ) + t + 1) := by
    refine Finset.prod_congr rfl (fun t _ => ?_); ring
  rw [e1, e2] at hc
  exact alg_lemma _ _ _ _ _ _ _ _ _ hp1 hf hM hc

/-- **Main theorem.** The explicit order-7, degree-63 recurrence
`Σ_{j=0}^{7} r_j(n) a(n+j) = 0` holds for every `n ≥ 0`. -/
theorem main (n : ℕ) : rawRec (fun m => (a m : ℚ)) n = 0 := by
  rw [rawRec_a, normRec_u, mul_zero]

/-- **Single-sum formula (16)** for every `n ≥ 1` (uses Bridges 1–2). -/
theorem single_sum (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = S n := by
  rw [bridge_kernel_lagrange n hn, collapse_single_sum n hn]

/-- The leading coefficient `r_7` is positive on `n ≥ 0`, so the recurrence and
`a(0..6)` determine the sequence. -/
theorem r7_pos (n : ℕ) : 0 < Raw.r7.eval (n : ℚ) := by
  have h := Raw.r7_coeffs_pos
  cases hr : Raw.r7 with
  | nil => exact absurd hr (by native_decide)
  | cons c cs => rw [hr] at h; exact P1.eval_pos_of_all_pos c cs h _ (Nat.cast_nonneg n)

end P09
