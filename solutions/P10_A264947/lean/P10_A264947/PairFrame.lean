import P10_A264947.ShortProof
import P10_A264947.RowPolynomial

/-! Exact rational state certificates at index four for the two archived
operators in the short proof. -/
namespace P10_A264947.Actual41
open Finset

def pairRows : List (List ℤ) := parseTable (a264947_archive% "pair28")
def kernelRows : List (List ℤ) := parseTable (a264947_archive% "kernel20")

/-- Row `t` of the frame gives the value at index `4+t` as a linear
combination of the initial coordinates. The first `d` rows form the identity.
Each additional row uses the archived recurrence at the next index. -/
def frameRows (d : ℕ) (op : List (List ℤ)) : ℕ → Array (Array ℚ)
  | 0 => Array.ofFn fun i : Fin d => Array.ofFn fun j : Fin d => if i = j then 1 else 0
  | t+1 =>
    let prev := frameRows d op t
    let cs := (op.map (fun row => (evalRow row (4+t) : ℚ))).toArray
    prev.push (Array.ofFn (fun j : Fin d =>
      -(∑ k : Fin d, cs[k.val]! * (prev[t+k.val]!)[j.val]!) / cs[d]!))

def pairStart := frameRows 28 pairRows 21
def kernelStart := frameRows 20 kernelRows 8

def pairCoeff (k : ℕ) (j : Fin 28) : ℚ :=
  let t := k-4
  if t < 49 then (pairStart[t]!)[j.val]! else ((frameRows 28 pairRows (t+1-28))[t]!)[j.val]!

def kernelCoeff (i : Fin 28) (j : Fin 20) : ℚ :=
  if i.val < 20 then (if i.val = j.val then 1 else 0) else (kernelStart[i.val]!)[j.val]!

noncomputable def covector {d : ℕ} (c : Fin d → ℚ) : (Fin d → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i, c i • LinearMap.proj i

theorem covector_apply {d : ℕ} (c x : Fin d → ℚ) :
    covector c x = ∑ i, c i * x i := by simp [covector, LinearMap.sum_apply]

/-- The actual order-28 pair frame, started with arbitrary rational values at indices 4…31. -/
noncomputable def pairFrame (k : ℕ) : PairState →ₗ[ℚ] ℚ := covector (pairCoeff k)

/-- The first 28 values of the solution of the order-20 factor, placed in the pair frame. -/
noncomputable def kernelFrame : (Fin 20 → ℚ) →ₗ[ℚ] PairState :=
  LinearMap.pi (fun i => covector (kernelCoeff i))

theorem kernelFrame_injective : Function.Injective kernelFrame := by
  have hcoord (v : Fin 20 → ℚ) (i : Fin 20) : kernelFrame v ⟨i.val, by omega⟩ = v i := by
    change covector (kernelCoeff _) v = _
    rw [covector_apply]
    simp [kernelCoeff, i.isLt, ← Fin.ext_iff, ite_mul]
  intro u v h
  funext i
  simpa only [hcoord] using congrFun h ⟨i.val, by omega⟩

theorem kernelFrame_rank : Module.finrank ℚ (LinearMap.range kernelFrame) = 20 := by
  have h := (LinearEquiv.ofInjective kernelFrame kernelFrame_injective).finrank_eq
  simpa using h.symm

/-- Each of the first eight residual observations evaluated at every basis state. -/
private def observationTable : Vector (Vector ℚ 28) 8 :=
  Vector.ofFn fun i : Fin 8 => Vector.ofFn fun j : Fin 28 =>
    ∑ k ∈ range 42, (evalRow (rows.getD k []) (4+i.val) : ℚ) * pairCoeff (4+i.val+k) j

private theorem firstEight_apply (v : PairState) (i : Fin 8) :
    firstEight pairFrame v i = ∑ j : Fin 28, observationTable[i.val][j.val] * v j := by
  change observation pairFrame (4+i.val) v = _
  rw [observation_apply]
  simp only [residualQ, pairFrame, covector_apply, mul_sum, observationTable,
    Vector.getElem_ofFn, sum_mul, mul_assoc]
  rw [sum_comm]
  push_cast
  rfl

/-- Gauss--Jordan on the first eight columns proposes a right inverse.
The exact identity below certifies the candidate independently of the algorithm. -/
private def inverseCandidate : Array (Array ℚ) := Id.run do
  let mut mat := Array.ofFn fun i : Fin 8 => Array.ofFn fun j : Fin 16 =>
    if h : j.val < 8 then observationTable[i.val][j.val] else if j.val = 8+i.val then 1 else 0
  for i in [0:8] do
    let row := mat[i]!
    let normalized := row.map (fun x => x / row[i]!)
    mat := mat.mapIdx (fun k r => if k = i then normalized else
      r.zipWith (fun x y => x - r[i]! * y) normalized)
  return mat

private def rankWitness (k : Fin 8) (j : Fin 28) : ℚ :=
  if j.val < 8 then (inverseCandidate[j.val]!)[8+k.val]! else 0

private theorem rightInverse :
    ∀ i k : Fin 8, (∑ j : Fin 28, observationTable[i.val][j.val] * rankWitness k j) =
      if i = k then 1 else 0 := by native_decide

/-- Rank eight over the rationals, using the actual integer coefficients of both operators. -/
theorem pairFrame_rank : Module.finrank ℚ (LinearMap.range (firstEight pairFrame)) = 8 := by
  have columns (k : Fin 8) : firstEight pairFrame (rankWitness k) = Pi.single k 1 := by
    funext i
    rw [firstEight_apply, rightInverse]
    by_cases h : i = k <;> simp [h]
  have surj : Function.Surjective (firstEight pairFrame) := by
    intro w
    refine ⟨∑ k : Fin 8, w k • rankWitness k, ?_⟩
    ext i
    simp [map_sum, columns, Finset.sum_apply, Pi.single_apply]
  rw [LinearMap.range_eq_top.mpr surj]
  simp

private theorem kernel_columns_zero :
    ∀ (i : Fin 8) (k : Fin 20),
      (∑ j : Fin 28, observationTable[i.val][j.val] * kernelCoeff j k) = 0 := by native_decide

/-- The concrete order-20 state space equals the kernel of the eight
observations. Lean checks all 160 entries of their product over the rationals. -/
theorem exact_initial_kernel :
    LinearMap.range kernelFrame = LinearMap.ker (firstEight pairFrame) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change firstEight pairFrame (kernelFrame v) i = 0
    rw [firstEight_apply]
    change (∑ j : Fin 28, observationTable[i.val][j.val] * covector (kernelCoeff j) v) = 0
    simp only [covector_apply, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, kernel_columns_zero]
    simp
  · have hd := (firstEight pairFrame).finrank_range_add_finrank_ker
    rw [pairFrame_rank] at hd
    have hdim : Module.finrank ℚ PairState = 28 := by simp [PairState]
    rw [kernelFrame_rank]
    omega

/-- Specialize Appendix B to the two archived frames. Both dimension
premises have been discharged. The remaining factor premise asserts the
order-20 solutions, embedded in the order-28 state at index four, have
zero residual at every later observation. -/
theorem countRecurrence_of_pair_frame (v : PairState) (other : ℕ → ℚ)
    (hcounts : ∀ k, 1 ≤ k → k ≤ 52 → (a k : ℤ) = prefixCounts[k]!)
    (hsplit : ∀ k ≥ 4, (a k : ℚ) = pairFrame k v + other k)
    (hother : ∀ n ≥ 4, residualQ other n = 0)
    (hfactor : ∀ n ≥ 12, LinearMap.range kernelFrame ≤ LinearMap.ker (observation pairFrame n)) :
    CountRecurrence := by
  apply countRecurrence_of_short_certificate pairFrame v other _ hcounts hsplit hother
    pairFrame_rank kernelFrame_rank
  intro n hn
  by_cases h : 12 ≤ n
  · exact hfactor n h
  · intro w hw
    rw [exact_initial_kernel] at hw
    let i : Fin 8 := ⟨n-4, by omega⟩
    have hh : firstEight pairFrame w = 0 := hw
    have hz : firstEight pairFrame w i = 0 := congrFun hh i
    have happ (Y : ℕ → PairState →ₗ[ℚ] ℚ) (x : PairState) (j : Fin 8) :
        firstEight Y x j = observation Y (4+j.val) x := rfl
    rw [happ, show 4+i.val = n by dsimp [i]; omega] at hz
    exact hz

/-- The prefix input from the independent row-counting algorithm can be
given entirely as diagonal coefficients of the polynomial of proper rows.
The factor 24 for the literal order-of-introduction rule holds by a proved bijection. -/
theorem countRecurrence_of_row_coefficients (v : PairState) (other : ℕ → ℚ)
    (hcoeff : ∀ k, 1 ≤ k → k ≤ 52 →
      ((((rowPolynomial k)^4).coeff (fun _ => k) : ℕ) : ℤ) = 24 * prefixCounts[k]!)
    (hsplit : ∀ k ≥ 4, (a k : ℚ) = pairFrame k v + other k)
    (hother : ∀ n ≥ 4, residualQ other n = 0)
    (hfactor : ∀ n ≥ 12, LinearMap.range kernelFrame ≤ LinearMap.ker (observation pairFrame n)) :
    CountRecurrence := by
  apply countRecurrence_of_pair_frame v other _ hsplit hother hfactor
  intro k hk hle
  have h := hcoeff k hk hle
  rw [four_rows_eq_count k hk] at h
  push_cast at h
  omega

end P10_A264947.Actual41
