import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Removing a nonzero matrix pivot by fraction-free Schur elimination.
The deletion of the first coordinate induces a linear equivalence of kernels. -/
namespace P10_A264947.Exclusion.Pivot

open Finset Matrix
variable {K : Type*} [Field K] {n : ℕ}

def reduced (A : Matrix (Fin (n+1)) (Fin (n+1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => A 0 0*A i.succ j.succ - A i.succ 0*A 0 j.succ

private def tailSum (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) (w : Fin n → K) : K :=
  ∑ j,A i j.succ*w j

private theorem reduced_mul (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (w : Fin n → K) (i : Fin n) :
    (reduced A).mulVec w i = A 0 0*tailSum A i.succ w - A i.succ 0*tailSum A 0 w := by
  simp [Matrix.mulVec,dotProduct,reduced,tailSum,Finset.mul_sum,Finset.sum_sub_distrib,sub_mul,mul_assoc]

private theorem full_mul (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (v : Fin (n+1) → K) (i : Fin (n+1)) :
    A.mulVec v i=A i 0*v 0 + tailSum A i (fun j => v j.succ) := by
  exact Fin.sum_univ_succ _

private theorem tail_kernel (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (v : Fin (n+1) → K) (hv : A.mulVec v=0) :
    (reduced A).mulVec (fun j => v j.succ) = 0 := by
  funext i
  have hi := congrFun hv i.succ
  have h0 := congrFun hv 0
  rw [full_mul] at hi h0
  simp only [Pi.zero_apply] at hi h0
  rw [reduced_mul]
  change A 0 0 * tailSum A i.succ _ - A i.succ 0 * tailSum A 0 _ = 0
  linear_combination A 0 0*hi - A i.succ 0*h0

private def tailMap (A : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    LinearMap.ker A.mulVecLin →ₗ[K] LinearMap.ker (reduced A).mulVecLin where
  toFun v := ⟨fun j => v.val j.succ,tail_kernel A v.val v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem tail_bijective (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (hp : A 0 0≠0) :
    Function.Bijective (tailMap A) := by
  constructor
  · intro v w eq
    have et : (fun j : Fin n => v.val j.succ) = (fun j => w.val j.succ) := congrArg Subtype.val eq
    have v0 := congrFun (show A.mulVec v.val=0 from v.property) 0
    have w0 := congrFun (show A.mulVec w.val=0 from w.property) 0
    rw [full_mul,et] at v0
    rw [full_mul] at w0
    have h0 : v.val 0=w.val 0 := mul_left_cancel₀ hp (by linear_combination v0-w0)
    apply Subtype.ext
    funext i
    exact Fin.cases h0 (fun j => congrFun et j) i
  · intro w
    let v : Fin (n+1) → K := Fin.cons (-tailSum A 0 w.val/(A 0 0)) w.val
    have h0 : A 0 0*v 0+tailSum A 0 w.val=0 := by
      simp only [v,Fin.cons_zero]
      field_simp
      ring
    have et : (fun j : Fin n => v j.succ)=w.val := by funext j; simp [v]
    have hv : A.mulVec v=0 := by
      funext i
      change A.mulVec v i=0
      refine Fin.cases (motive := fun h => A.mulVec v h=0) ?_ (fun j => ?_) i
      · rw [full_mul,et]; exact h0
      · have hj := congrFun (show (reduced A).mulVec w.val=0 from w.property) j
        rw [reduced_mul] at hj
        simp only [Pi.zero_apply] at hj
        rw [full_mul,et]
        change A j.succ 0*v 0+tailSum A j.succ w.val=0
        apply (mul_eq_zero.mp ?_).resolve_left hp
        linear_combination A j.succ 0*h0 + hj
    exact ⟨⟨v,hv⟩,Subtype.ext et⟩

/-- A nonzero pivot contributes precisely one to the mathematical matrix rank. -/
theorem rank_reduced (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (hp : A 0 0≠0) :
    A.rank = (reduced A).rank+1 := by
  let equiv := LinearEquiv.ofBijective (tailMap A) (tail_bijective A hp)
  have he := equiv.finrank_eq
  have full := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have part := LinearMap.finrank_range_add_finrank_ker (reduced A).mulVecLin
  simp only [Module.finrank_pi,Fintype.card_fin] at full part
  change A.rank + Module.finrank K (LinearMap.ker A.mulVecLin)=n+1 at full
  change (reduced A).rank + Module.finrank K (LinearMap.ker (reduced A).mulVecLin)=n at part
  omega

theorem det_ne_zero_of_rank (A : Matrix (Fin n) (Fin n) K) (h : A.rank=n) : A.det≠0 := by
  have hn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  simp only [Module.finrank_pi,Fintype.card_fin] at hn
  change A.rank+Module.finrank K (LinearMap.ker A.mulVecLin)=n at hn
  have empty : LinearMap.ker A.mulVecLin=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp empty)))

end P10_A264947.Exclusion.Pivot
