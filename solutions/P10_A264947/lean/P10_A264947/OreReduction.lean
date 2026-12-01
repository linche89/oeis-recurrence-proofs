import P10_A264947.Actual41
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

/-! Division-free right reduction for polynomial shift operators. The
specialized remainders are computed at integers; a proved degree bound
promotes enough exact zeros to a polynomial identity in characteristic zero. -/
namespace P10_A264947.Ore
open Finset Polynomial

/-- Eliminate the top shift of `A` using the shift by `j` of the order-`s` divisor.
`K j i` is its coefficient at relative shift `i`, translated in the argument by `j`. -/
def step {R : Type*} [Ring R] (s j : ℕ) (K : ℕ → ℕ → R) (A : Vector R (s+j+1)) :
    Vector R (s+j) :=
  let h := K j s
  let b := A[s+j]
  Vector.ofFn fun i : Fin (s+j) =>
    h * A[i.val] - if j ≤ i.val then b * K j (i.val-j) else 0

/-- Remainder of an operator of order `s+t-1`, with all `t` leading
coefficients cleared by multiplication rather than division. -/
def remainder {R : Type*} [Ring R] (s : ℕ) (K : ℕ → ℕ → R) :
    (t : ℕ) → Vector R (s+t) → Vector R s
  | 0, A => A
  | j+1, A => remainder s K j (step s j K A)

theorem map_remainder {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (s t : ℕ)
    (K : ℕ → ℕ → R) (A : Vector R (s+t)) :
    (remainder s K t A).map φ = remainder s (fun j i => φ (K j i)) t (A.map φ) := by
  induction t with
  | zero => rfl
  | succ j ih =>
    simp only [remainder, ih]
    congr 1
    ext i hi
    simp only [step, Vector.getElem_map, Vector.getElem_ofFn, map_sub, map_mul]
    split <;> simp

/-- A shifted integer polynomial represented by its ascending Horner coefficients. -/
noncomputable def shifted (cs : List ℤ) (j : ℕ) : ℤ[X] :=
  cs.foldr (fun c v => C c + (X + C (j : ℤ))*v) 0

theorem eval_shifted (cs : List ℤ) (j : ℕ) (x : ℤ) :
    (shifted cs j).eval x = Actual41.evalRow cs (x+j) := by
  induction cs with
  | nil => simp [shifted, Actual41.evalRow]
  | cons c cs ih =>
    change (C c + (X+C (j : ℤ))*shifted cs j).eval x =
      c + (x+j)*Actual41.evalRow cs (x+j)
    simp [ih]

theorem shifted_degree (cs : List ℤ) (j : ℕ) : (shifted cs j).natDegree ≤ cs.length-1 := by
  induction cs with
  | nil => simp [shifted]
  | cons c cs ih =>
    change (C c + (X + C (j : ℤ))*shifted cs j).natDegree ≤ cs.length+1-1
    cases cs with
    | nil => simp [shifted]
    | cons d rest =>
      apply (natDegree_add_le ..).trans
      apply max_le
      · simp
      · apply (natDegree_mul_le ..).trans
        rw [natDegree_X_add_C]
        simp at ih ⊢
        omega

theorem remainder_degree (s t d e : ℕ) (K : ℕ → ℕ → ℤ[X]) (A : Vector ℤ[X] (s+t))
    (hk : ∀ j k, (K j k).natDegree ≤ e) (ha : ∀ i : Fin (s+t), A[i.val].natDegree ≤ d) :
    ∀ i : Fin s, (remainder s K t A)[i.val].natDegree ≤ d+t*e := by
  induction t generalizing d with
  | zero => simpa [remainder] using ha
  | succ j ih =>
    intro i
    have hd : ∀ k : Fin (s+j), (step s j K A)[k.val].natDegree ≤ d+e := by
      intro k
      simp only [step, Vector.getElem_ofFn]
      apply (natDegree_sub_le ..).trans
      apply max_le
      · have h := ha ⟨k.val, by omega⟩
        have h' := hk j s
        exact (natDegree_mul_le ..).trans (by dsimp at h; omega)
      · split
        · have h := ha ⟨s+j, by omega⟩
          exact (natDegree_mul_le ..).trans (Nat.add_le_add h (hk j _))
        · simp
    have h := ih (d+e) (step s j K A) hd i
    simpa only [remainder, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

/-- It is enough to right-reduce at consecutive nonnegative integer arguments.
The bound comes from at most one multiplication by a divisor coefficient per step. -/
theorem remainder_zero_of_samples (s t d e : ℕ) (K : ℕ → ℕ → ℤ[X]) (A : Vector ℤ[X] (s+t))
    (hk : ∀ j k, (K j k).natDegree ≤ e) (ha : ∀ i : Fin (s+t), A[i.val].natDegree ≤ d)
    (hs : ∀ x : Fin (d+t*e+1),
      remainder s (fun j i => (K j i).eval (x.val : ℤ)) t (A.map (Polynomial.eval (x.val : ℤ))) =
        Vector.replicate s 0) : remainder s K t A = Vector.replicate s 0 := by
  ext1 i hi
  simp only [Vector.getElem_replicate]
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (remainder s K t A)[i]
    (f := fun x : Fin (d+t*e+1) => (x.val : ℤ)) (by
      intro a b h
      change (a.val : ℤ) = (b.val : ℤ) at h
      exact Fin.ext (by exact_mod_cast h))
  · intro x
    have hm := map_remainder (Polynomial.evalRingHom (x.val : ℤ)) s t K A
    change (remainder s K t A).map _ = _ at hm
    rw [show remainder s (fun j k => (Polynomial.evalRingHom (x.val : ℤ)) (K j k)) t
      (A.map (Polynomial.evalRingHom (x.val : ℤ))) = Vector.replicate s 0 from hs x] at hm
    have hh := congrArg (fun v : Vector ℤ s => v[i]) hm
    simpa using hh
  · simpa using Nat.lt_succ_of_le (remainder_degree s t d e K A hk ha ⟨i, hi⟩)

end P10_A264947.Ore
