import P04_A172572.Certificate
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Edge counts and valuations for A172572

Statement layer and the elementary lemmas of the proof (paper, Section 4):

* `edgeSum` : formula (1), `a(N) = Σ_k (Σ k_e)! / Π k_e!` over edge-multiplicity vectors of
  `K₆` with all degrees `N`;
* `residual` : the residual-graph lemma (`Σ ρ_e ≥ 2q`);
* `val_bound` : the valuation bound `v_p M(k) ≥ 2 (t - s)` (Legendre + residual lemma);
* `pair_mul_modEq`, `oddProd_mod_four` : the two congruences used in the unit-ratio lemma;
-/

open Finset

namespace P04_A172572

/-- Endpoints of the 15 edges of the complete graph `K₆`. -/
def edge : Fin 15 → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

/-- incidence indicator -/
def inc (v : Fin 6) (e : Fin 15) : ℕ := if (edge e).1 = v ∨ (edge e).2 = v then 1 else 0

/-- degree of vertex `v` in the multigraph with edge multiplicities `k` -/
def deg (k : Fin 15 → ℕ) (v : Fin 6) : ℕ := ∑ e, inc v e * k e

/-- the multinomial coefficient `M(k) = (Σ k_e)! / Π k_e!` -/
def mult (k : Fin 15 → ℕ) : ℕ := Nat.multinomial univ k

/-- Formula (1): sum of `M(k)` over all edge-multiplicity vectors with all six degrees `N`. -/
def edgeSum (N : ℕ) : ℕ :=
  ∑ k ∈ (univ : Finset (Fin 15 → Fin (N + 1))).filter
      (fun k => ∀ v, deg (fun e => (k e : ℕ)) v = N), mult (fun e => (k e : ℕ))

theorem edgeSum_one : edgeSum 1 = 90 := by native_decide

/-! ### The residual-graph lemma -/

lemma inc_add_le (e0 e : Fin 15) :
    inc (edge e0).1 e + inc (edge e0).2 e ≤ 1 + (if e = e0 then 1 else 0) := by
  revert e0 e; decide

lemma inc_self₁ (e0 : Fin 15) : inc (edge e0).1 e0 = 1 := by revert e0; decide
lemma inc_self₂ (e0 : Fin 15) : inc (edge e0).2 e0 = 1 := by revert e0; decide
lemma sum_inc (e : Fin 15) : ∑ v, inc v e = 2 := by revert e; decide

lemma deg_two_endpoints (ρ : Fin 15 → ℕ) (e0 : Fin 15) :
    deg ρ (edge e0).1 + deg ρ (edge e0).2 ≤ (∑ e, ρ e) + ρ e0 := by
  unfold deg
  rw [← sum_add_distrib]
  calc ∑ e, (inc (edge e0).1 e * ρ e + inc (edge e0).2 e * ρ e)
      = ∑ e, (inc (edge e0).1 e + inc (edge e0).2 e) * ρ e := by
        refine sum_congr rfl (fun e _ => ?_); ring
    _ ≤ ∑ e, (1 + (if e = e0 then 1 else 0)) * ρ e :=
        sum_le_sum (fun e _ => Nat.mul_le_mul_right _ (inc_add_le e0 e))
    _ = (∑ e, ρ e) + ρ e0 := by
        simp [add_mul, sum_add_distrib, ite_mul]

lemma le_deg (ρ : Fin 15 → ℕ) (e0 : Fin 15) (v : Fin 6) (hv : inc v e0 = 1) : ρ e0 ≤ deg ρ v := by
  unfold deg
  calc ρ e0 = inc v e0 * ρ e0 := by rw [hv, one_mul]
    _ ≤ ∑ e, inc v e * ρ e :=
        single_le_sum (f := fun e => inc v e * ρ e) (fun _ _ => Nat.zero_le _) (mem_univ e0)

/-- **Residual-graph lemma.** If all residues are `< q`, all residual degrees and the residual
total are multiples of `q`, and some residue is nonzero, then the residual total is `≥ 2q`.
(This is where simplicity of `K₆` is used.) -/
theorem residual (q : ℕ) (ρ : Fin 15 → ℕ) (hlt : ∀ e, ρ e < q) (hdeg : ∀ v, q ∣ deg ρ v)
    (hS : q ∣ ∑ e, ρ e) (hne : ∃ e, ρ e ≠ 0) : 2 * q ≤ ∑ e, ρ e := by
  obtain ⟨e0, he0⟩ := hne
  have hpos : 0 < ρ e0 := Nat.pos_of_ne_zero he0
  have hu : q ≤ deg ρ (edge e0).1 :=
    Nat.le_of_dvd (lt_of_lt_of_le hpos (le_deg ρ e0 _ (inc_self₁ e0))) (hdeg _)
  have hw : q ≤ deg ρ (edge e0).2 :=
    Nat.le_of_dvd (lt_of_lt_of_le hpos (le_deg ρ e0 _ (inc_self₂ e0))) (hdeg _)
  have h2 := deg_two_endpoints ρ e0
  have hq := hlt e0
  have hlt' : q < ∑ e, ρ e := by omega
  obtain ⟨c, hc⟩ := hS
  rw [hc] at hlt' ⊢
  have : 1 < c := by
    by_contra h
    have h' : c ≤ 1 := not_lt.mp h
    interval_cases c <;> simp at hlt'
  nlinarith

/-! ### Legendre-type valuation bound -/

lemma sum_eq_three_mul (k : Fin 15 → ℕ) (N : ℕ) (hdeg : ∀ v, deg k v = N) :
    ∑ e, k e = 3 * N := by
  have h : ∑ v, deg k v = 2 * ∑ e, k e := by
    unfold deg
    rw [sum_comm, mul_sum]
    refine sum_congr rfl (fun e _ => ?_)
    rw [← sum_mul, sum_inc]
  simp only [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

private def edgeRow (e : Fin 15) (v : Fin 6) : Fin 2 :=
  if (edge e).1 = v ∨ (edge e).2 = v then 1 else 0

private lemma edgeRow_val (e : Fin 15) (v : Fin 6) : (edgeRow e v : ℕ) = inc v e := by
  unfold edgeRow inc
  split <;> rfl

private lemma edgeRow_sum (e : Fin 15) : ∑ v, (edgeRow e v : ℕ) = 2 := by
  simpa only [edgeRow_val] using sum_inc e

private lemma edgeRow_inj : Function.Injective edgeRow := by
  change ∀ x y : Fin 15, edgeRow x = edgeRow y → x = y
  decide

private lemma edgeRow_covers : ∀ r : Fin 6 → Fin 2, (∑ v, (r v : ℕ)) = 2 →
    ∃ e, edgeRow e = r := by decide

private abbrev EdgePolynomial := AddMonoidAlgebra ℕ (Fin 6 → ℕ)

private noncomputable def edgeMonomial (e : Fin 15) : EdgePolynomial :=
  AddMonoidAlgebra.single (fun v => inc v e) 1

/-- Expanding the power by ordered choices gives exactly the valid matrices. -/
private theorem coeff_edge_words (N : ℕ) :
    ((∑ e, edgeMonomial e) ^ (3 * N)).coeff (fun _ => N) = a N := by
  classical
  rw [sum_pow', Fintype.piFinset_univ, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [edgeMonomial, AddMonoidAlgebra.prod_single, Finset.prod_const_one,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  unfold a
  apply card_bij (fun w _ i => edgeRow (w i))
  · intro w hw
    have he := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _, fun i => edgeRow_sum _, fun v => ?_⟩
    simpa only [edgeRow_val, Finset.sum_apply] using congrFun he v
  · intro w _ w' _ h
    exact funext fun i => edgeRow_inj (congrFun h i)
  · intro M hM
    obtain ⟨hr, hc⟩ := (mem_filter.mp hM).2
    choose w hw using fun i => edgeRow_covers (M i) (hr i)
    refine ⟨w, mem_filter.mpr ⟨mem_univ _, ?_⟩, funext hw⟩
    ext v
    simpa only [Finset.sum_apply, ← edgeRow_val, hw] using hc v

/-- Grouping the same expansion by edge multiplicity produces a multinomial weight. -/
private theorem coeff_edge_mult (N : ℕ) :
    ((∑ e, edgeMonomial e) ^ (3 * N)).coeff (fun _ => N) = edgeSum N := by
  classical
  rw [sum_pow_eq_sum_piAntidiag, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hdegree (k : Fin 15 → ℕ) :
      (∑ e, k e • (fun v : Fin 6 => inc v e)) = fun v => deg k v := by
    ext v
    simp [Finset.sum_apply, nsmul_eq_mul, deg, mul_comm]
  simp only [edgeMonomial, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.prod_single,
    prod_const_one, AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.coeff_single_zero_mul,
    Nat.cast_id, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hdegree, funext_iff,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  unfold edgeSum
  symm
  apply sum_bij (fun (k : Fin 15 → Fin (N + 1)) _ e => (k e : ℕ))
  · intro k hk
    have hd := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_piAntidiag.mpr ⟨sum_eq_three_mul _ N hd, fun e _ => mem_univ e⟩, hd⟩
  · intro k _ l _ he
    exact funext fun e => Fin.ext (congrFun he e)
  · intro k hk
    have hd := (mem_filter.mp hk).2
    have hb (e : Fin 15) : k e < N + 1 := by
      have h := le_deg k e _ (inc_self₁ e)
      rw [hd] at h
      omega
    exact ⟨fun e => ⟨k e, hb e⟩, mem_filter.mpr ⟨mem_univ _, hd⟩, rfl⟩
  · intro k _
    rfl

/-- Each admissible row is an edge of `K₆`. Counting the ordered rows with fixed column
sums, then grouping them by edge multiplicity, gives formula (1) for every `N`. -/
theorem a_eq_edgeSum (N : ℕ) : a N = edgeSum N :=
  (coeff_edge_words N).symm.trans (coeff_edge_mult N)

lemma sum_div_le (k : Fin 15 → ℕ) (m : ℕ) : ∑ e, k e / m ≤ (∑ e, k e) / m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [Nat.le_div_iff_mul_le hm, sum_mul]
  exact sum_le_sum (fun e _ => Nat.div_mul_le_self _ _)

/-- At a level `q = p^i` dividing `N`, with some `k_e` not divisible by `q`,
the Legendre carry `⌊K/q⌋ - Σ ⌊k_e/q⌋` is at least `2`. -/
lemma carry_ge_two (k : Fin 15 → ℕ) (N q : ℕ) (hq : 0 < q) (hdeg : ∀ v, deg k v = N)
    (hqN : q ∣ N) (hne : ∃ e, ¬ q ∣ k e) : ∑ e, k e / q + 2 ≤ (∑ e, k e) / q := by
  set ρ : Fin 15 → ℕ := fun e => k e % q with hρ
  have hK : ∑ e, k e = q * ∑ e, k e / q + ∑ e, ρ e := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun e _ => (Nat.div_add_mod (k e) q).symm)
  have hdegρ : ∀ v, q ∣ deg ρ v := by
    intro v
    have h1 : deg k v = q * ∑ e, inc v e * (k e / q) + deg ρ v := by
      unfold deg
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl (fun e _ => ?_)
      have := Nat.div_add_mod (k e) q
      calc inc v e * k e = inc v e * (q * (k e / q) + k e % q) := by rw [this]
        _ = _ := by ring
    have h2 : q ∣ deg k v := by rw [hdeg v]; exact hqN
    rw [h1] at h2
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h2
  have hS : q ∣ ∑ e, ρ e := by
    have h3 : q ∣ ∑ e, k e := by rw [sum_eq_three_mul k N hdeg]; exact dvd_mul_of_dvd_right hqN 3
    rw [hK] at h3
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h3
  have hne' : ∃ e, ρ e ≠ 0 := by
    obtain ⟨e, he⟩ := hne
    exact ⟨e, fun h => he (Nat.dvd_of_mod_eq_zero h)⟩
  have hres := residual q ρ (fun e => Nat.mod_lt _ hq) hdegρ hS hne'
  obtain ⟨c, hc⟩ := hS
  have hc2 : 2 ≤ c := by
    rw [hc] at hres
    exact Nat.le_of_mul_le_mul_left (by linarith) hq
  rw [hK, hc, ← mul_add, Nat.mul_div_cancel_left _ hq]
  omega

lemma mult_spec (k : Fin 15 → ℕ) : (∏ e, (k e).factorial) * mult k = (∑ e, k e).factorial :=
  Nat.multinomial_spec univ k

lemma padicValNat_prod' {ι : Type*} [DecidableEq ι] (p : ℕ) [hp : Fact p.Prime] (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha,
      padicValNat.mul (hf a) (prod_ne_zero_iff.mpr fun i _ => hf i), ih]

lemma padicValNat_prod_factorial (p : ℕ) [hp : Fact p.Prime] (k : Fin 15 → ℕ) :
    padicValNat p (∏ e, (k e).factorial) = ∑ e, padicValNat p (k e).factorial :=
  padicValNat_prod' p univ (fun e => (k e).factorial) (fun e => Nat.factorial_ne_zero _)

/-- **Valuation bound (3).** If all six degrees equal `N`, `p^t ∣ N`, and some `k_e` is not
divisible by `p^(s+1)`, then `v_p M(k) ≥ 2 (t - s)`. -/
theorem val_bound (p : ℕ) [hp : Fact p.Prime] (k : Fin 15 → ℕ) (N t s : ℕ) (hN : 0 < N)
    (hdeg : ∀ v, deg k v = N) (ht : p ^ t ∣ N) (hs : ∃ e, ¬ p ^ (s + 1) ∣ k e) :
    2 * (t - s) ≤ padicValNat p (mult k) := by
  set K := ∑ e, k e with hKdef
  have hK3 : K = 3 * N := sum_eq_three_mul k N hdeg
  have hKpos : 0 < K := by omega
  set b := Nat.log p K + 1 with hb
  have hblt : Nat.log p K < b := Nat.lt_succ_self _
  have hspec := mult_spec k
  have hv : padicValNat p K.factorial
      = padicValNat p (∏ e, (k e).factorial) + padicValNat p (mult k) := by
    rw [← hspec]
    exact padicValNat.mul (prod_ne_zero_iff.mpr (fun e _ => Nat.factorial_ne_zero _))
      (Nat.multinomial_pos univ k).ne'
  rw [padicValNat_prod_factorial] at hv
  have hle : ∀ e, k e ≤ K := fun e =>
    single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ e)
  have hfe : ∀ e, padicValNat p (k e).factorial = ∑ i ∈ Ico 1 b, k e / p ^ i := by
    intro e
    rcases Nat.eq_zero_or_pos (k e) with h0 | hpos
    · rw [h0]; simp
    · exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_mono_right (hle e)) hblt)
  have hK : padicValNat p K.factorial = ∑ i ∈ Ico 1 b, K / p ^ i := padicValNat_factorial hblt
  simp only [hfe] at hv
  rw [hK, sum_comm] at hv
  -- termwise comparison
  have hp1 : 1 < p := hp.out.one_lt
  have htb : t < b := by
    have hpt : p ^ t ≤ K := Nat.le_of_dvd hKpos (dvd_trans ht (by rw [hK3]; exact dvd_mul_left N 3))
    have : t ≤ Nat.log p K := Nat.le_log_of_pow_le hp1 hpt
    omega
  have key : ∑ i ∈ Ico 1 b, ∑ e, k e / p ^ i + 2 * (t - s) ≤ ∑ i ∈ Ico 1 b, K / p ^ i := by
    have hsplit : ∀ i ∈ Ico 1 b,
        ∑ e, k e / p ^ i + (if s + 1 ≤ i ∧ i ≤ t then 2 else 0) ≤ K / p ^ i := by
      intro i hi
      split_ifs with h
      · apply carry_ge_two k N (p ^ i) (pow_pos hp.out.pos i) hdeg
          (dvd_trans (pow_dvd_pow p h.2) ht)
        obtain ⟨e, he⟩ := hs
        exact ⟨e, fun hd => he (dvd_trans (pow_dvd_pow p h.1) hd)⟩
      · simpa using sum_div_le k (p ^ i)
    have hcount : ∑ i ∈ Ico 1 b, (if s + 1 ≤ i ∧ i ≤ t then 2 else 0) = 2 * (t - s) := by
      rw [← sum_filter, sum_const, smul_eq_mul]
      have : (Ico 1 b).filter (fun i => s + 1 ≤ i ∧ i ≤ t) = Ico (s + 1) (t + 1) := by
        ext i; simp only [mem_filter, mem_Ico]; omega
      rw [this, Nat.card_Ico]; ring_nf; omega
    calc ∑ i ∈ Ico 1 b, ∑ e, k e / p ^ i + 2 * (t - s)
        = ∑ i ∈ Ico 1 b, (∑ e, k e / p ^ i + (if s + 1 ≤ i ∧ i ≤ t then 2 else 0)) := by
          rw [sum_add_distrib, hcount]
      _ ≤ _ := sum_le_sum hsplit
  omega

/-! ### The congruences behind the unit-ratio lemma -/

/-- Pairing `j ↔ q - j` inside a block: `(hq + j)(hq + q - j) ≡ j (q - j) (mod q²)`. -/
theorem pair_mul_modEq (h q j : ℤ) :
    (h * q + j) * (h * q + q - j) - j * (q - j) = q ^ 2 * (h ^ 2 + h) := by ring

/-- product of the odd numbers `1·3·…·(2a-1)` -/
def oddProd : ℕ → ℤ
  | 0 => 1
  | a + 1 => oddProd a * (2 * a + 1)

/-- `U₂(2a) ≡ (-1)^⌊a/2⌋ (mod 4)` (paper, eq. (4.6)). -/
theorem oddProd_mod_four (a : ℕ) : oddProd a ≡ (-1) ^ (a / 2) [ZMOD 4] := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    match a, ih with
    | 0, _ => simp [oddProd]
    | 1, _ => simp [oddProd]
    | a + 2, ih =>
      have h := ih a (by omega)
      have e : oddProd (a + 2) = oddProd a * ((2 * a + 1) * (2 * a + 3)) := by
        simp only [oddProd]; push_cast; ring
      have hdiv : (a + 2) / 2 = a / 2 + 1 := by omega
      rw [e, hdiv, pow_succ]
      have h2 : (2 * (a:ℤ) + 1) * (2 * a + 3) ≡ -1 [ZMOD 4] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-(a:ℤ) ^ 2 - 2 * a - 1, by ring⟩
      exact Int.ModEq.mul h h2

end P04_A172572
