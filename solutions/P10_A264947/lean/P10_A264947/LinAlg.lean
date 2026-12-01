/-
# The global linear-algebra lemma (fully proved, no `sorry`)

This file formalizes the algebraic core of the global construction of
the order-416 recurrence, over an arbitrary commutative domain `R`. For A264947
we take `R = ℤ[n]`. The one hypothesis on `R` is

`SumSqZero R`: a finite sum of squares vanishes only if every term vanishes.

* `sumSqZero_intPoly` : ℤ[X] satisfies `SumSqZero`. Proof: evaluate at every
  integer, then use that a polynomial with infinitely many zeros is 0.
* `symm_nilpotent_eq_zero` : a symmetric nilpotent matrix is zero.
* `gram_annihilation` : let `G = W Wᵀ` and let `q` be any polynomial with
  `charpoly G ∣ (X q)^e`. Then `G q(G) = 0` and `Wᵀ q(G) = 0`.
* `gram_diag_ne_zero` : if moreover `q(0) ≠ 0` and some `v` with `Wᵀ v = 0` has
  `v l ≠ 0`, then `q(G)_{l l} ≠ 0`. This is the nonvanishing of the last coefficient.
* `scalar_relation_of_state` : the cleared-state identity turns `Wᵀ p = 0` into
  a scalar relation at every integer index.
* `first_dependence_propagation` : over a field with a ring endomorphism `σ`,
  when the rows satisfy `H (j+1) = σ(H j) · C`, the row `H k` (with `k` the
  number of columns) lies in the span of `H 0, …, H (k-1)`.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Polynomial Matrix

namespace P10_A264947

/-- A commutative ring in which a finite sum of squares is zero only if all terms are zero
(the "formally real" property, stated for `Fin m`-indexed families). -/
def SumSqZero (R : Type*) [CommRing R] : Prop :=
  ∀ (m : ℕ) (f : Fin m → R), ∑ i, f i * f i = 0 → ∀ i, f i = 0

/-- `ℤ[X]` is formally real in the above sense. -/
theorem sumSqZero_intPoly : SumSqZero (Polynomial ℤ) := by
  intro m f h i
  apply Polynomial.funext
  intro r
  have hr : ∑ j, (f j).eval r * (f j).eval r = 0 := by
    have := congrArg (Polynomial.eval r) h
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_mul] using this
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (f j).eval r * (f j).eval r :=
    fun j _ => mul_self_nonneg _
  have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hr i (Finset.mem_univ _)
  simpa using mul_self_eq_zero.1 this

variable {R : Type*} [CommRing R]

/-- If `Tᵀ T = 0` then `T = 0` (formally real coefficients). -/
theorem eq_zero_of_transpose_mul_self (hR : SumSqZero R) {a b : ℕ}
    (T : Matrix (Fin a) (Fin b) R) (h : Tᵀ * T = 0) : T = 0 := by
  ext i j
  have hjj := congrFun (congrFun h j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hjj
  exact hR a (fun k => T k j) hjj i

/-- A symmetric matrix with square zero is zero. -/
theorem symm_sq_eq_zero (hR : SumSqZero R) {N : ℕ} (T : Matrix (Fin N) (Fin N) R)
    (hT : Tᵀ = T) (h2 : T * T = 0) : T = 0 := by
  apply eq_zero_of_transpose_mul_self hR
  rw [hT]; exact h2

/-- A symmetric nilpotent matrix over a formally real ring is zero. -/
theorem symm_nilpotent_eq_zero (hR : SumSqZero R) {N : ℕ} (S : Matrix (Fin N) (Fin N) R)
    (hS : Sᵀ = S) {e : ℕ} (he : S ^ e = 0) : S = 0 := by
  have key : ∀ k : ℕ, S ^ (2 ^ k) = 0 → S = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      apply symm_sq_eq_zero hR
      · rw [Matrix.transpose_pow, hS]
      · rw [← pow_add, ← two_mul, ← pow_succ']; exact hk
  apply key e
  have : e ≤ 2 ^ e := (Nat.lt_two_pow_self).le
  rw [← Nat.add_sub_cancel' this, pow_add, he, zero_mul]

/-- Polynomials in a symmetric matrix are symmetric. -/
theorem aeval_transpose_of_symm {N : ℕ} (G : Matrix (Fin N) (Fin N) R) (hG : Gᵀ = G)
    (p : R[X]) : (aeval G p)ᵀ = aeval G p := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow, hG]

theorem gram_symm {N k : ℕ} (W : Matrix (Fin N) (Fin k) R) : (W * Wᵀ)ᵀ = W * Wᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **Annihilation.** If `charpoly G ∣ (X q)^e` for the Gram matrix `G = W Wᵀ`,
then `G q(G) = 0` and `Wᵀ q(G) = 0`. No diagonalizability is used. -/
theorem gram_annihilation (hR : SumSqZero R) {N k : ℕ} (W : Matrix (Fin N) (Fin k) R)
    (q : R[X]) {e : ℕ} (hdiv : (W * Wᵀ).charpoly ∣ (X * q) ^ e) :
    W * Wᵀ * aeval (W * Wᵀ) q = 0 ∧ Wᵀ * aeval (W * Wᵀ) q = 0 := by
  set G := W * Wᵀ with hGdef
  have hGs : Gᵀ = G := gram_symm W
  have hS : G * aeval G q = 0 := by
    have hsym : (aeval G (X * q))ᵀ = aeval G (X * q) := aeval_transpose_of_symm G hGs _
    have hpow : (aeval G (X * q)) ^ e = 0 := by
      obtain ⟨c, hc⟩ := hdiv
      rw [← map_pow, hc, map_mul, Matrix.aeval_self_charpoly, zero_mul]
    have := symm_nilpotent_eq_zero hR _ hsym hpow
    simpa [map_mul, aeval_X] using this
  refine ⟨hS, ?_⟩
  apply eq_zero_of_transpose_mul_self hR
  have hMs : (aeval G q)ᵀ = aeval G q := aeval_transpose_of_symm G hGs q
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hMs, Matrix.mul_assoc,
    ← Matrix.mul_assoc W, ← hGdef, hS, Matrix.mul_zero]

/-- **Nonvanishing.** If in addition `q(0) ≠ 0`, `R` is a domain, and `Wᵀ v = 0` for some
`v` with `v l ≠ 0`, then the diagonal entry `q(G)_{l l}` is nonzero. -/
theorem gram_diag_ne_zero [IsDomain R] (hR : SumSqZero R) {N k : ℕ}
    (W : Matrix (Fin N) (Fin k) R) (q : R[X]) {e : ℕ}
    (hdiv : (W * Wᵀ).charpoly ∣ (X * q) ^ e) (hq0 : q.coeff 0 ≠ 0)
    (v : Fin N → R) (hv : Wᵀ *ᵥ v = 0) (l : Fin N) (hvl : v l ≠ 0) :
    aeval (W * Wᵀ) q l l ≠ 0 := by
  set G := W * Wᵀ with hGdef
  set M := aeval G q with hMdef
  have hGs : Gᵀ = G := gram_symm W
  have hMs : Mᵀ = M := aeval_transpose_of_symm G hGs q
  have hGM : G * M = 0 := (gram_annihilation hR W q hdiv).1
  -- `q = X * divX q + C q₀`
  set r := q.divX
  have hq : q = X * r + C (q.coeff 0) := (X_mul_divX_add q).symm
  have hMexp : M = G * aeval G r + (q.coeff 0) • (1 : Matrix (Fin N) (Fin N) R) := by
    rw [hMdef]; conv_lhs => rw [hq]
    rw [map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have hcomm : G * aeval G r = aeval G r * G := by
    have h1 : aeval G (X * r) = G * aeval G r := by simp
    have h2 : aeval G (r * X) = aeval G r * G := by simp
    rw [← h1, ← h2, mul_comm]
  have hMG : M * G = 0 := by
    have : M * G = G * M := by
      have h1 : aeval G (X * q) = G * aeval G q := by simp
      have h2 : aeval G (q * X) = aeval G q * G := by simp
      rw [hMdef, ← h1, ← h2, mul_comm]
    rw [this, hGM]
  have hGv : G *ᵥ v = 0 := by
    rw [hGdef, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hMv : M *ᵥ v = (q.coeff 0) • v := by
    rw [hMexp, Matrix.add_mulVec, hcomm, ← Matrix.mulVec_mulVec, hGv, Matrix.mulVec_zero,
      zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hMM : M * M = (q.coeff 0) • M := by
    have h0 : M * M = M * (G * aeval G r + (q.coeff 0) • (1 : Matrix (Fin N) (Fin N) R)) :=
      congrArg (fun Y => M * Y) hMexp
    rw [h0, Matrix.mul_add, ← Matrix.mul_assoc, hMG, Matrix.zero_mul, zero_add,
      Matrix.mul_smul, Matrix.mul_one]
  intro hll
  have hrow : ∀ j, M l j = 0 := by
    have h := congrFun (congrFun hMM l) l
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hll, mul_zero] at h
    have h' : ∑ j, M l j * M l j = 0 := by
      have hsymm : ∀ i j, M i j = M j i := fun i j => by
        rw [← Matrix.transpose_apply M j i, hMs]
      rw [← h]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsymm j l]
    exact hR N (fun j => M l j) h'
  have h1 := congrFun hMv l
  simp only [Matrix.mulVec, dotProduct, hrow, zero_mul, Finset.sum_const_zero,
    Pi.smul_apply, smul_eq_mul] at h1
  exact (mul_ne_zero hq0 hvl) h1.symm

/-- **The scalar relation.** Suppose `Wᵀ p = 0` over `ℤ[X]`, and at an integer `n` the
cleared state identity `Σ_j W_{ℓ j}(n) u_j = B(n) a(n+ℓ)` holds for every row `ℓ`.
Then `Σ_ℓ (B p_ℓ)(n) a(n+ℓ) = 0`. -/
theorem scalar_relation_of_state {N k : ℕ} (W : Matrix (Fin N) (Fin k) (Polynomial ℤ))
    (p : Fin N → Polynomial ℤ) (hp : Wᵀ *ᵥ p = 0) (B : Polynomial ℤ) (n : ℤ)
    (u : Fin k → ℤ) (a : Fin N → ℤ)
    (hstate : ∀ ℓ, ∑ j, (W ℓ j).eval n * u j = B.eval n * a ℓ) :
    ∑ ℓ, (B * p ℓ).eval n * a ℓ = 0 := by
  have hcol : ∀ j, ∑ ℓ, (W ℓ j).eval n * (p ℓ).eval n = 0 := by
    intro j
    have := congrArg (Polynomial.eval n) (congrFun hp j)
    simpa [Matrix.mulVec, dotProduct, Polynomial.eval_finsetSum, mul_comm] using this
  calc ∑ ℓ, (B * p ℓ).eval n * a ℓ
      = ∑ ℓ, (p ℓ).eval n * (B.eval n * a ℓ) := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_; rw [Polynomial.eval_mul]; ring
    _ = ∑ ℓ, (p ℓ).eval n * ∑ j, (W ℓ j).eval n * u j := by simp_rw [hstate]
    _ = ∑ j, (∑ ℓ, (W ℓ j).eval n * (p ℓ).eval n) * u j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_; ring
    _ = 0 := by simp [hcol]

/-- A choice of `q` that always works: write `charpoly G = X^s q` with `X ∤ q`.
Then `q(0) ≠ 0` and `charpoly G ∣ (X q)^(s+1)`. (The paper uses the squarefree part of
`charpoly G` divided by `X`; it also satisfies both hypotheses.) -/
theorem exists_good_q {N : ℕ} [IsDomain R] (G : Matrix (Fin N) (Fin N) R) :
    ∃ q : R[X], ∃ e : ℕ, q.coeff 0 ≠ 0 ∧ G.charpoly ∣ (X * q) ^ e := by
  obtain ⟨q, hq, hnd⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd G.charpoly (Matrix.charpoly_monic G).ne_zero 0
  simp only [map_zero, sub_zero] at hq hnd
  set s := G.charpoly.rootMultiplicity 0
  refine ⟨q, s + 1, ?_, ?_⟩
  · intro h; exact hnd (X_dvd_iff.2 h)
  · refine ⟨X * q ^ s, ?_⟩
    rw [hq, mul_pow, pow_succ, pow_succ]; ring

/-! ### First linear dependence propagation -/

section Propagation
variable {K : Type*} [Field K]

/-- Over a field `K` with a ring endomorphism `σ` (for A264947, the shift `n ↦ n+1` on
`ℚ(n)`), let the rows `H j ∈ K^k` satisfy `H (j+1) = σ(H j) ⬝ C`. Then `H k` lies in the
span of `H 0, …, H (k-1)`. So the rows `0..k` admit a kernel relation whose last
coefficient is `1`. -/
theorem first_dependence_propagation (σ : K →+* K) {k : ℕ} (C : Matrix (Fin k) (Fin k) K)
    (H : ℕ → Fin k → K) (hH : ∀ j, H (j + 1) = (fun i => σ (H j i)) ᵥ* C) :
    ∃ α : Fin k → K, H k = ∑ i, α i • H i := by
  classical
  have notLI : ¬ LinearIndependent K (fun i : Fin (k + 1) => H i) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  have hex : ∃ m, ¬ LinearIndependent K (fun i : Fin (m + 1) => H i) := ⟨k, notLI⟩
  set m := Nat.find hex with hmdef
  have hm : ¬ LinearIndependent K (fun i : Fin (m + 1) => H i) := Nat.find_spec hex
  have hmk : m ≤ k := Nat.find_min' hex notLI
  -- the first `m` rows are independent
  have hli : LinearIndependent K (fun i : Fin m => H i) := by
    rcases Nat.eq_zero_or_eq_succ_pred m with h0 | h1
    · rw [h0]; exact linearIndependent_empty_type
    · have hlt : m - 1 < m := by omega
      have := Nat.find_min hex hlt
      push Not at this
      have e : m - 1 + 1 = m := by omega
      rw [e] at this
      exact this
  let V : Submodule K (Fin k → K) := Submodule.span K (Set.range fun i : Fin m => H i)
  have hHm : H m ∈ V := by
    have hsnoc : (fun i : Fin (m + 1) => H i) = Fin.snoc (fun i : Fin m => H i) (H m) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    rw [hsnoc, linearIndependent_finSnoc] at hm
    by_contra hc
    exact hm ⟨hli, hc⟩
  have hprop : ∀ j, m ≤ j → H j ∈ V := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hHm
    | succ j _ ih =>
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 ih
      have hσ : (fun i => σ (H j i)) = ∑ t : Fin m, σ (c t) • (fun i => σ (H t i)) := by
        funext i
        rw [← hc]
        simp [Finset.sum_apply, map_sum, map_mul]
      rw [hH j, hσ, Matrix.sum_vecMul]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [Matrix.smul_vecMul, ← hH]
      refine Submodule.smul_mem _ _ ?_
      by_cases ht : (t : ℕ) + 1 < m
      · exact Submodule.subset_span ⟨⟨t + 1, ht⟩, rfl⟩
      · have : (t : ℕ) + 1 = m := by omega
        rw [this]; exact hHm
  have hk : H k ∈ Submodule.span K (Set.range fun i : Fin k => H i) := by
    refine Submodule.span_mono ?_ (hprop k hmk)
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE hmk i, rfl⟩
  exact (Submodule.mem_span_range_iff_exists_fun K).1 hk |>.imp fun α h => h.symm
end Propagation

end P10_A264947
