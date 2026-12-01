import P10_A264947.ExclusionCheck
import P10_A264947.Defs

namespace P10_A264947

open Finset Matrix

/-- A rational recurrence of order at most r and degree at most d valid at every positive index. -/
def HasRecurrence (r d : ℕ) : Prop :=
  ∃ c : Fin (r + 1) → Fin (d + 1) → ℚ, c ≠ 0 ∧
    ∀ n : ℕ, 1 ≤ n → ∑ j, ∑ k, c j k * (n : ℚ) ^ (k : ℕ) * (a (n + j) : ℚ) = 0

namespace Exclusion

/-- Modular nonsingularity of the stored sample matrix rules out a rational
recurrence once the entries used in that box agree with the original count. -/
theorem no_recurrence_of_nonsingular (r d : ℕ)
    (ht : ∀ k : ℕ, k ≤ (r+1)*(d+1)+r → (a k : K) = (Checks.terms65521[k]! : K))
    (hdet : (asMatrix (sampleTable r d)).det ≠ 0) : ¬ HasRecurrence r d := by
  let N := (r+1)*(d+1)
  let e : Fin (r+1) × Fin (d+1) ≃ Fin N := finProdFinEquiv
  let A : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j =>
    ((i.val+1 : ℕ) : ℤ)^((e.symm j).2.val) * (a (i.val+1+(e.symm j).1.val) : ℤ)
  have hmod : (Int.castRingHom K).mapMatrix A = asMatrix (sampleTable r d) := by
    ext i j
    have hi := i.isLt
    have hj := (e.symm j).1.isLt
    have he := ht (i.val+1+(e.symm j).1.val) (by change i.val < (r+1)*(d+1) at hi;omega)
    change (((((i.val+1 : ℕ) : ℤ)^((e.symm j).2.val) * (a _ : ℤ)) : ℤ) : K) = _
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, he]
    simp only [asMatrix, sampleTable, Matrix.of_apply, Vector.getElem_ofFn, ZMod.natCast_mod,
      Nat.cast_mul, Nat.cast_pow]
    rfl
  have hZ : A.det ≠ 0 := by
    intro hz
    apply hdet
    rw [← hmod, ← RingHom.map_det, hz, map_zero]
  let Q := (Int.castRingHom ℚ).mapMatrix A
  have hQ : Q.det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    change (A.det : ℚ) ≠ 0
    exact_mod_cast hZ
  rintro ⟨c,hn,hr⟩
  let v (j : Fin N) := c (e.symm j).1 (e.symm j).2
  have null : Q.mulVec v = 0 := by
    funext i
    change (∑ j, Q i j * v j) = 0
    rw [← e.sum_comp (fun j => Q i j * v j), Fintype.sum_prod_type]
    calc
      _ = ∑ j, ∑ k, c j k * ((i.val+1 : ℕ) : ℚ)^k.val * (a (i.val+1+j) : ℚ) := by
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        simp only [Q,A,v,RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          e.symm_apply_apply, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
        ring
      _ = 0 := hr _ (by omega)
  have zero : v = 0 := (Matrix.mulVec_injective_of_det_ne_zero hQ)
    (null.trans (Matrix.mulVec_zero Q).symm)
  apply hn
  funext j k
  simpa [v] using congrFun zero (e (j,k))

end Exclusion
end P10_A264947
