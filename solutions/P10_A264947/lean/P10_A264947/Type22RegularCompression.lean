import P10_A264947.OrePseudoRegular
import P10_A264947.Type22CompressionCheck

/-! The checked type-22 left multiple preserves the actual regular primitives;
only the leading Euler coefficient and its inverse are used in the elimination. -/
namespace P10_A264947.Type22.Ore
open Grid Mellin EulerAction OrePseudo Finset Type4.Hermite

variable {K A : Type*} [Field K] [Field A] [CharZero A] [Algebra K A]

theorem compressed_mem_exact (S : Subalgebra K A) (P : ClosedPeriod K A) (D : Derivation K A A)
    (φ : A) (v : Axis → A) (ht : v .t=(P.t:A)) (htS : (P.t:A)∈S)
    (hθ : ∀ f, P.theta f=(P.t:A)*D f) (cx : Function.Commute P.theta P.dx)
    (cy : Function.Commute P.theta P.dy) (hS : ∀ a∈S, P.theta a∈S)
    (hlc : val (P.t:A) leadingRow≠0) (hinv : (val (P.t:A) leadingRow)⁻¹∈S)
    (h : ExactIn S P (∑ k : Fin 7, (Hermite.operatorCoeff k.val).eval v*D^[k.val] φ)) :
    ExactIn S P (action P operator22.differential φ) := by
  have hbase : ExactIn S P (action P baseTheta φ) := by
    rw [baseTheta_action P D hθ v ht φ]
    exact scaled_exact h (S.pow_mem htS _) (by simp [P.dx_t]) (by simp [P.dy_t])
  have hframes (j : ℕ) (hj : j<49) : ExactIn S P (∑ k ∈ range (6+j+1),
      val (P.t:A) (frame j k)*P.theta^[k] φ) := by
    obtain ⟨eq,len,_⟩ := frame_check ⟨j,hj⟩
    change ExactIn S P (∑ k ∈ range (6+j+1), val (P.t:A) ((frames.getD j []).getD k []) * P.theta^[k] φ)
    rw [← len]
    change ExactIn S P (action P (frames.getD j []) φ)
    rw [eq]
    have it (i : ℕ) : ExactIn S P (action P ((Checks.thetaMul^[i]) baseTheta) φ) := by
      induction i with
      | zero => exact hbase
      | succ i ih =>
        rw [Function.iterate_succ_apply',theta_action]
        exact derive_exact _ hS cx cy ih
    exact it j
  have zero : ExactIn S P (applyRow P φ 6 remainder) := by
    refine ⟨0,S.zero_mem,0,S.zero_mem,?_⟩
    simp only [map_zero,add_zero,applyRow]
    apply sum_eq_zero
    intro j hj
    rw [val_zero _ (remainder_zero pseudo_remainder_checked ⟨j,mem_range.mp hj⟩),zero_mul]
  have he := exactIn_of_remainder S P φ 6 49 leadingRow frame operator22.differential htS hlc hinv
    (fun j hj => (frame_check ⟨j,hj⟩).2.2) hframes zero
  have len : operator22.differential.length=55 := by native_decide
  simpa only [action,len,applyRow,Nat.reduceAdd] using he

/-- The actual two primitives for the thirteen forward shifts lie in S. -/
theorem forward_mem_exact (S : Subalgebra K A) (P : ClosedPeriod K A) (φ : A)
    (he : ExactIn S P (action P operator22.differential φ)) :
    ExactIn S P (∑ j : Fin (operator22.order+1), ∑ k : Fin operator22.differential.length,
      (operator22.entry j.val k.val:A) * (((P.t^(operator22.exponent j.val k.val):Aˣ):A) * P.theta^[k.val] φ)) := by
  obtain ⟨u,hu,v,hv,h⟩ := he
  refine ⟨u,hu,v,hv,?_⟩
  rw [← h,action,← Fin.sum_univ_eq_sum_range,sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← operator22.regroup_column regroup22 P.t k,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc]

end P10_A264947.Type22.Ore
