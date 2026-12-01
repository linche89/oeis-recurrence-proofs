import P10_A264947.Actual41
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The finite-to-infinite step of the short order-41 proof in Appendix B. -/
namespace P10_A264947.Actual41

open Finset

abbrev PairState := Fin 28 → ℚ

/-- Application of the integer operator in the archive to a rational sequence. -/
def residualQ (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ range 42, (evalRow (rows.getD j []) n : ℚ) * u (n+j)

private theorem sum_range_list (f : ℕ → ℚ) (k : ℕ) :
    (∑ j ∈ range k, f j) = ((List.range k).map f).sum := by
  induction k with
  | zero => simp
  | succ k ih => simp [sum_range_succ, List.range_succ, ih]

private theorem residualQ_cast (u : ℕ → ℤ) (n : ℕ) :
    residualQ (fun k => (u k : ℚ)) n = (residual u n : ℚ) := by
  simp [residualQ, sum_range_list, residual, List.map_map, Function.comp_def]

/-- For an initial state of the order-28 pair operator, `Y k` gives the solution
value at absolute index `k`. Applying the order-41 operator gives a linear observation. -/
noncomputable def observation (Y : ℕ → PairState →ₗ[ℚ] ℚ) (n : ℕ) : PairState →ₗ[ℚ] ℚ :=
  ∑ j ∈ range 42, (evalRow (rows.getD j []) n : ℚ) • Y (n+j)

theorem observation_apply (Y : ℕ → PairState →ₗ[ℚ] ℚ) (n : ℕ) (v : PairState) :
    observation Y n v = residualQ (fun k => Y k v) n := by
  simp [observation, residualQ, LinearMap.sum_apply]

noncomputable def firstEight (Y : ℕ → PairState →ₗ[ℚ] ℚ) : PairState →ₗ[ℚ] (Fin 8 → ℚ) :=
  LinearMap.pi (fun i : Fin 8 => observation Y (4+i.val))

/-- If the first eight residual observations have rank eight and a dimension-20
right-factor space is annihilated on the ray, its initial states are exactly the
kernel of the first eight observations. -/
theorem firstEight_ker (Y : ℕ → PairState →ₗ[ℚ] ℚ) (K : Submodule ℚ PairState)
    (h8 : Module.finrank ℚ (LinearMap.range (firstEight Y)) = 8)
    (h20 : Module.finrank ℚ K = 20)
    (hfactor : ∀ n ≥ 4, K ≤ LinearMap.ker (observation Y n)) :
    LinearMap.ker (firstEight Y) = K := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro v h
    apply LinearMap.mem_ker.mpr
    funext i
    exact hfactor (4+i.val) (by omega) h
  · have hd := (firstEight Y).finrank_range_add_finrank_ker
    have hdim : Module.finrank ℚ PairState = 28 := by simp [PairState]
    omega

private theorem literal_initial
    (hcounts : ∀ k, 1 ≤ k → k ≤ 52 → (a k : ℤ) = prefixCounts[k]!)
    (n : ℕ) (h1 : 1 ≤ n) (h11 : n ≤ 11) : residual (fun k => (a k : ℤ)) n = 0 := by
  have h := prefix_residual (⟨n, by omega⟩ : Fin 40)
  change residual (fun k => prefixCounts[k]!) n = 0 at h
  rw [← h]
  unfold residual
  congr 1
  apply List.map_congr_left
  intro j hj
  dsimp only
  rw [hcounts (n+j) (by omega) (by have := List.mem_range.mp hj; omega)]

/-- Apply the short proof to the *literal* A264947 and the *published* operator.
The inputs identify the first 52 counts, give the state representation of the
pair and the remaining components on the ray, and supply the rank and right-factor
certificates. Initial residuals and the implication at every later index follow here. -/
theorem countRecurrence_of_short_certificate
    (Y : ℕ → PairState →ₗ[ℚ] ℚ) (v : PairState) (other : ℕ → ℚ)
    (K : Submodule ℚ PairState)
    (hcounts : ∀ k, 1 ≤ k → k ≤ 52 → (a k : ℤ) = prefixCounts[k]!)
    (hsplit : ∀ k ≥ 4, (a k : ℚ) = Y k v + other k)
    (hother : ∀ n ≥ 4, residualQ other n = 0)
    (h8 : Module.finrank ℚ (LinearMap.range (firstEight Y)) = 8)
    (h20 : Module.finrank ℚ K = 20)
    (hfactor : ∀ n ≥ 4, K ≤ LinearMap.ker (observation Y n)) : CountRecurrence := by
  have pair (n : ℕ) (hn : 4 ≤ n) :
      residualQ (fun k => (a k : ℚ)) n = observation Y n v := by
    rw [observation_apply, ← add_zero (residualQ (fun k => Y k v) n), ← hother n hn]
    unfold residualQ
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    rw [hsplit (n+j) (by omega), mul_add]
  have castCount (n : ℕ) : residualQ (fun k => (a k : ℚ)) n =
      (residual (fun k => (a k : ℤ)) n : ℚ) := by
    simpa using residualQ_cast (fun k => (a k : ℤ)) n
  have hstate : v ∈ LinearMap.ker (firstEight Y) := by
    apply LinearMap.mem_ker.mpr
    funext i
    change observation Y (4+i.val) v = 0
    rw [← pair _ (by omega), castCount, literal_initial hcounts _ (by omega) (by omega)]
    norm_num
  rw [firstEight_ker Y K h8 h20 hfactor] at hstate
  intro n hn
  by_cases h : 4 ≤ n
  · have hz : observation Y n v = 0 := hfactor n h hstate
    rw [← pair n h, castCount] at hz
    exact_mod_cast hz
  · exact literal_initial hcounts n hn (by omega)

end P10_A264947.Actual41
