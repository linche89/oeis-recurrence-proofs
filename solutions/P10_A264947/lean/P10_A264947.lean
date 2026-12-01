/-
# P10 — A264947: scalar and component recurrences

The expanded order-41 operator from Appendix B is in `Actual41`.
`Actual41.actual_count_recurrence` proves its equation for the literal array count
at every positive integer, using the original spectral integrals.
The original main results (see `paper/main.pdf`) are:

1. `spectral_decomposition` — for `n ≥ 1`, `a(n)` is the sum of five spectral components.
   Each component satisfies an explicit integer P-recurrence with forward orders 5, 31→253,
   22→12, 211→145, 1111→1. This is the main, explicitly usable result.
   The five periods are realized on one admissible torus. The two-form
   certificates have regular primitives there and their divergences integrate to zero.
2. `scalar_recurrence` — `a` satisfies a nonzero scalar recurrence of order 416 with
   coefficients in `ℤ[n]`, valid for every `n ≥ 1`. It is derived from (1), from the
   cleared-state construction `global_state`, and from the
   linear-algebra lemmas in `LinAlg.lean`.
3. `no_recurrence_36_37`, `no_recurrence_37_36` — there is no recurrence valid for all `n ≥ 1`
   in these order–degree boxes. The computed ranks over the field of 65521 elements
   are the ranks of the actual sample matrices. The order-41 recurrence recovers
   every sample residue from the original counts.

The certificate-layer facts checked here by computation (`native_decide`) are:
small values; the type-4 Ore identity and Mellin conversion; nonvanishing of every leading
coefficient at all `n ≥ 1`; orders and degrees of the supplied component recurrences; and the
recurrence of the geometric component.
-/
import P10_A264947.Defs
import P10_A264947.Actual41
import P10_A264947.ShortProof
import P10_A264947.PairFrame
import P10_A264947.Prefix52
import P10_A264947.ComponentAssembly
import P10_A264947.LinAlg
import P10_A264947.MellinOperators
import P10_A264947.CompactInverseMellin
import P10_A264947.Type211Chart
import P10_A264947.Type211RegularExact
import P10_A264947.Type31RegularExact
import P10_A264947.Type31AngularMoment
import P10_A264947.Type211ColorDiscriminant
import P10_A264947.Type22QuadraticPeriod
import P10_A264947.StateSum
import P10_A264947.TailShift
import P10_A264947.Checks
import P10_A264947.Type4OperatorChecks
import P10_A264947.Type4ActualPeriod
import P10_A264947.OriginalJointPeriods
import P10_A264947.ActualCountRecurrence
import P10_A264947.ExclusionResult
import P10_A264947.Minor36_37
import P10_A264947.Minor37_36
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators

open Polynomial Matrix

namespace P10_A264947
open Checks

/-! ## Recurrence data and the recurrence predicate -/

/-- The integer polynomial with ascending coefficient list `l`. -/
noncomputable def polyOfList (l : List Int) : Polynomial ℤ :=
  ((List.range l.length).map fun i => C (l.getD i 0) * X ^ i).sum

/-- `c` satisfies the recurrence with coefficient rows `rows` (row `j` = coefficients of
`c_j(n)`, ascending in `n`): `Σ_j c_j(n) c(n+j) = 0` for every `n ≥ 1`. -/
def SatisfiesRec (rows : List (List Int)) (c : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∑ j ∈ Finset.range rows.length, (((polyOfList (rows.getD j [])).eval (n : ℤ) : ℤ) : ℚ) * c (n + j) = 0

/-- The five component recurrences, in the order 4, 31, 22, 211, 1111. -/
def recs : Fin 5 → List (List Int) := ![rec4, rec31, rec22, rec211, rec1111]

/-! ## Certificate layer (computations) -/

/-- Forward orders 5, 12, 253, 145 and coefficient degrees 24, 54, 16, 9. -/
theorem orders_degrees : orders_ok = true ∧ degrees_ok = true := by
  constructor <;> native_decide

/-- For each nontrivial component, every coefficient of `c_r(n+1)` has the same strict sign.
So the leading coefficient has no zero at any `n ≥ 1`. -/
theorem leading_coefficients_ok :
    leadPositive rec4 = true ∧ leadPositive rec22 = true ∧
    leadPositive rec31 = true ∧ leadPositive rec211 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- The geometric (type 1111) component `κ (-3)^n` satisfies its recurrence. -/
theorem component1111 (κ : ℚ) : SatisfiesRec rec1111 (fun n => κ * (-3) ^ n) := by
  intro n _
  simp [rec1111, polyOfList, Finset.sum_range_succ, pow_succ]
  ring

/-! ## (1) The spectral decomposition (bridge) -/

private theorem row_sum_formula (cs : List ℤ) (x : ℤ) :
    (∑ j ∈ Finset.range cs.length, cs.getD j 0 * x^j) = Actual41.evalRow cs x := by
  induction cs with
  | nil => simp [Actual41.evalRow]
  | cons c cs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ,
      ← mul_assoc, ← Finset.sum_mul, ih]
    change Actual41.evalRow cs x*x+c = c+x*Actual41.evalRow cs x
    ring

private theorem eval_list_row (cs : List ℤ) (x : ℤ) : (polyOfList cs).eval x = Actual41.evalRow cs x := by
  have rangeSum (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  simpa [polyOfList, Polynomial.eval_listSum, List.map_map, Function.comp_def, rangeSum] using
    row_sum_formula cs x

private theorem rational_positive (rows : List (List ℤ)) (f : ℕ → ℂ) (h : Mellin.PositiveRec rows f) :
    SatisfiesRec rows (fun n => Actual41.rationalPart (f n)) := by
  intro n hn
  have he := congrArg Actual41.rationalPart (h n hn)
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at he
  simpa only [eval_list_row] using he

/-- The explicit torus fixes the five sequences. The Euler-operator certificate supplies
the first component recurrence, and the product of the four roots supplies the fifth. -/
theorem spectral_of_four_periods
    (m4 : Mellin.Type4Model (TorusComponents.component baseRadii 0))
    (h31 : Mellin.PositiveRec rec31 (TorusComponents.component baseRadii 1))
    (h22 : Mellin.PositiveRec rec22 (TorusComponents.component baseRadii 2))
    (h211 : Mellin.PositiveRec rec211 (TorusComponents.component baseRadii 3)) :
    ∃ c : Fin 5 → ℕ → ℚ, (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = ∑ σ, c σ n) ∧
      ∀ σ, SatisfiesRec (recs σ) (c σ) := by
  refine ⟨fun i n => Actual41.rationalPart (TorusComponents.component baseRadii i n), ?_, ?_⟩
  · intro n hn
    have h := congrArg Actual41.rationalPart (TorusComponents.base_sum n hn)
    simpa only [map_sum, Actual41.rationalPart_nat] using h
  · intro i
    fin_cases i
    · exact rational_positive _ _ (Mellin.type4_positive m4 mellin4_conversion)
    · exact rational_positive _ _ h31
    · exact rational_positive _ _ h22
    · exact rational_positive _ _ h211
    · exact rational_positive _ _ Mellin.geometric_positive


/-- The actual type-4 and geometric recurrences on a common contour supply
two of the five equations for the original decomposition. -/
theorem spectral_on_regular_torus (r : Fin 4 → ℂ) (hr : ∏ i, r i = 1)
    (reg : TorusComponents.IsRegular r)
    (h4 : Mellin.PositiveRec rec4 (TorusComponents.component r 0))
    (h31 : Mellin.PositiveRec rec31 (TorusComponents.component r 1))
    (h22 : Mellin.PositiveRec rec22 (TorusComponents.component r 2))
    (h211 : Mellin.PositiveRec rec211 (TorusComponents.component r 3)) :
    ∃ c : Fin 5 → ℕ → ℚ, (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = ∑ σ, c σ n) ∧
      ∀ σ, SatisfiesRec (recs σ) (c σ) := by
  refine ⟨fun i n => Actual41.rationalPart (TorusComponents.component r i n), ?_, ?_⟩
  · intro n hn
    have h := congrArg Actual41.rationalPart (TorusComponents.sum_components r hr reg n hn)
    simpa only [map_sum, Actual41.rationalPart_nat] using h
  · have last : Mellin.PositiveRec rec1111 (TorusComponents.component r 4) := by
      intro n hn
      have h := TorusComponents.last_step r hr reg n hn
      simp [rec1111, Actual41.evalRow, Finset.sum_range_succ, Algebra.smul_def]
      linear_combination h
    intro i
    fin_cases i
    · exact rational_positive _ _ h4
    · exact rational_positive _ _ h31
    · exact rational_positive _ _ h22
    · exact rational_positive _ _ h211
    · exact rational_positive _ _ last

/-- The five component recurrences for the literal array counts on a common
admissible contour. -/
theorem spectral_decomposition :
    ∃ c : Fin 5 → ℕ → ℚ, (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = ∑ σ, c σ n) ∧
      ∀ σ, SatisfiesRec (recs σ) (c σ) := by
  obtain ⟨r,hr,reg,h4,h31,h22,h211⟩ := original_joint_periods
  exact spectral_on_regular_torus r hr reg h4 h31 h22 h211

/-! ## (2) The scalar order-416 recurrence -/

private def componentOrder : Fin 5 → ℕ := ![5,253,12,145,1]

private def evalOneList (l : List ℤ) : ℤ :=
  ((List.range l.length).map fun i => l.getD i 0).sum

private theorem eval_one_list (l : List ℤ) : (polyOfList l).eval 1 = evalOneList l := by
  simp [polyOfList, evalOneList, Polynomial.eval_listSum, List.map_map, Function.comp_def]

/-- Dimensions and a nonzero evaluation of each leading polynomial from the supplied lists. -/
private theorem component_shape : ∀ i : Fin 5, (recs i).length = componentOrder i+1 ∧
    evalOneList ((recs i).getD (componentOrder i) []) ≠ 0 := by native_decide

/-- Clear all shifts of the five scalar recurrences into 416 coordinates, find a polynomial
left dependence and translate it to put a nonzero coefficient in position 416. -/
theorem global_state
    (h : ∃ c : Fin 5 → ℕ → ℚ, (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = ∑ σ, c σ n) ∧
      ∀ σ, SatisfiesRec (recs σ) (c σ)) :
    ∃ (W : Matrix (Fin 417) (Fin 416) (Polynomial ℤ)) (B : Polynomial ℤ)
      (u : ℕ → Fin 416 → ℚ) (v : Fin 417 → Polynomial ℤ),
      B ≠ 0 ∧ Wᵀ *ᵥ v = 0 ∧ v (Fin.last 416) ≠ 0 ∧
      ∀ n : ℕ, 1 ≤ n → ∀ ℓ : Fin 417,
        ∑ j, (((W ℓ j).eval (n : ℤ) : ℤ) : ℚ) * u n j = ((B.eval (n : ℤ) : ℤ) : ℚ) * a (n + ℓ) := by
  obtain ⟨f, hs, hr⟩ := h
  let p (i : Fin 5) (j : Fin (componentOrder i+1)) := polyOfList ((recs i).getD j [])
  have top (i : Fin 5) : p i (Fin.last (componentOrder i)) ≠ 0 := by
    intro hzero
    have h := congrArg (Polynomial.eval (1:ℤ)) hzero
    change (polyOfList ((recs i).getD (componentOrder i) [])).eval 1 = _ at h
    rw [eval_one_list, Polynomial.eval_zero] at h
    exact (component_shape i).2 h
  have rowRec (i : Fin 5) (n : ℕ) (hn : 1 ≤ n) :
      (∑ j : Fin (componentOrder i), evNat n (p i j.castSucc) * f i (n+j)) +
      evNat n (p i (Fin.last (componentOrder i))) * f i (n+componentOrder i) = 0 := by
    let term (j : ℕ) := evNat n (polyOfList ((recs i).getD j [])) * f i (n+j)
    have hh : ∑ j ∈ Finset.range (recs i).length, term j = 0 := hr i n hn
    rw [(component_shape i).1, Finset.sum_range_succ] at hh
    change (∑ j : Fin (componentOrder i), term j) + term (componentOrder i) = 0
    rw [Fin.sum_univ_eq_sum_range]
    exact hh
  obtain ⟨v,hv,hrec⟩ := component_sum_relation componentOrder
    (by decide : ∑ i : Fin 5, componentOrder i = 416) p top f (fun n => (a n : ℚ)) hs rowRec
  obtain ⟨q,hq,qt⟩ := move_to_last v hv (fun n => (a n : ℚ)) (by
    intro n hn
    simpa [evNat] using hrec n hn)
  simpa [evNat] using state_of_top_relation (fun n => (a n : ℚ)) q hq (by
    intro n hn
    simpa [evNat] using qt n hn)


/-- Evaluation at an integer, followed by the cast to `ℚ`. -/
noncomputable def evQ (n : ℤ) : Polynomial ℤ →+* ℚ :=
  (Int.castRingHom ℚ).comp (Polynomial.evalRingHom n)

/-- Generic scalar relation, over an arbitrary target ring. -/
theorem scalar_relation_hom {S : Type*} [CommRing S] {N k : ℕ}
    (W : Matrix (Fin N) (Fin k) (Polynomial ℤ)) (p : Fin N → Polynomial ℤ) (hp : Wᵀ *ᵥ p = 0)
    (B : Polynomial ℤ) (φ : Polynomial ℤ →+* S) (u : Fin k → S) (x : Fin N → S)
    (hstate : ∀ ℓ, ∑ j, φ (W ℓ j) * u j = φ B * x ℓ) :
    ∑ ℓ, φ (B * p ℓ) * x ℓ = 0 := by
  have hcol : ∀ j, ∑ ℓ, φ (W ℓ j) * φ (p ℓ) = 0 := by
    intro j
    have := congrArg φ (congrFun hp j)
    simpa [Matrix.mulVec, dotProduct, map_sum, mul_comm] using this
  calc ∑ ℓ, φ (B * p ℓ) * x ℓ
      = ∑ ℓ, φ (p ℓ) * (φ B * x ℓ) := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_; rw [map_mul]; ring
    _ = ∑ ℓ, φ (p ℓ) * ∑ j, φ (W ℓ j) * u j := by simp_rw [hstate]
    _ = ∑ j, (∑ ℓ, φ (W ℓ j) * φ (p ℓ)) * u j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_; ring
    _ = 0 := by simp [hcol]

/-- The composition step of Theorem (ii), stated for arbitrary data `W, B, u, v`. -/
theorem scalar_recurrence_of_data {N k : ℕ} (W : Matrix (Fin (N + 1)) (Fin k) (Polynomial ℤ))
    (B : Polynomial ℤ) (u : ℕ → Fin k → ℚ) (v : Fin (N + 1) → Polynomial ℤ)
    (hB : B ≠ 0) (hv : Wᵀ *ᵥ v = 0) (hvl : v (Fin.last N) ≠ 0)
    (hstate : ∀ n : ℕ, 1 ≤ n → ∀ ℓ : Fin (N + 1),
        ∑ j, (((W ℓ j).eval (n : ℤ) : ℤ) : ℚ) * u n j = ((B.eval (n : ℤ) : ℤ) : ℚ) * a (n + ℓ)) :
    ∃ P : Fin (N + 1) → Polynomial ℤ, P (Fin.last N) ≠ 0 ∧
      ∀ n : ℕ, 1 ≤ n → ∑ ℓ : Fin (N + 1), (P ℓ).eval (n : ℤ) * (a (n + ℓ) : ℤ) = 0 := by
  obtain ⟨q, e, hq0, hdiv⟩ := exists_good_q (W * Wᵀ)
  have hWM : Wᵀ * aeval (W * Wᵀ) q = 0 := (gram_annihilation sumSqZero_intPoly W q hdiv).2
  let p : Fin (N + 1) → Polynomial ℤ := fun ℓ => aeval (W * Wᵀ) q ℓ (Fin.last N)
  have hp : Wᵀ *ᵥ p = 0 := by
    funext j
    have := congrFun (congrFun hWM j) (Fin.last N)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, p] using this
  refine ⟨fun ℓ => B * p ℓ, ?_, ?_⟩
  · exact mul_ne_zero hB (gram_diag_ne_zero sumSqZero_intPoly W q hdiv hq0 v hv _ hvl)
  · intro n hn
    have hQ := scalar_relation_hom W p hp B (evQ n) (u n) (fun ℓ => (a (n + ℓ) : ℚ))
      (fun ℓ => by simpa [evQ] using hstate n hn ℓ)
    have : ((∑ ℓ : Fin (N + 1), ((B * p ℓ).eval (n : ℤ)) * (a (n + ℓ) : ℤ) : ℤ) : ℚ) = 0 := by
      simpa [evQ] using hQ
    exact_mod_cast this

/-- **Main theorem (ii).** A264947 satisfies a nonzero order-416 recurrence with integer
polynomial coefficients, valid for every `n ≥ 1`. The coefficient vector is
`P = B · q(G) e_416` with `G = W Wᵀ`. -/
theorem scalar_recurrence :
    ∃ P : Fin 417 → Polynomial ℤ, P (Fin.last 416) ≠ 0 ∧
      ∀ n : ℕ, 1 ≤ n → ∑ ℓ : Fin 417, (P ℓ).eval (n : ℤ) * (a (n + ℓ) : ℤ) = 0 := by
  obtain ⟨W, B, u, v, hB, hv, hvl, hstate⟩ := global_state spectral_decomposition
  exact scalar_recurrence_of_data W B u v hB hv hvl hstate

/-! ## (3) Exclusion of small recurrences -/

-- `minor_36_37` and `minor_37_36` (full rank mod 65521) are proved in `Minor36_37.lean`
-- and `Minor37_36.lean`.
-- `no_recurrence_36_37_of_countRecurrence` and `no_recurrence_37_36_of_countRecurrence`
-- combine independent determinant certificates with the literal prefix and all 1439
-- verified modular windows of the order-41 operator.

/-- The computed rank agrees with mathematical rank over the residue field.
The order-41 recurrence identifies the archived sample residues with the literal count. -/
theorem exclusion_sound (r d : ℕ) (hsize : (r + 1) * (d + 1) + r ≤ 1480)
    (hrank : minorRank r d = (r + 1) * (d + 1)) : ¬ HasRecurrence r d :=
  exclusion_sound_of_countRecurrence Actual41.actual_count_recurrence r d hsize hrank

/-- **Main theorem (iii-a).** No recurrence with order ≤ 36 and degree ≤ 37. -/
theorem no_recurrence_36_37 : ¬ HasRecurrence 36 37 :=
  exclusion_sound 36 37 (by norm_num) minor_36_37

/-- **Main theorem (iii-b).** No recurrence with order ≤ 37 and degree ≤ 36. -/
theorem no_recurrence_37_36 : ¬ HasRecurrence 37 36 :=
  exclusion_sound 37 36 (by norm_num) minor_37_36

end P10_A264947
