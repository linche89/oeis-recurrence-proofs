import P10_A264947.EulerAction

namespace P10_A264947.Type4
open Finset Checks Data Mellin EulerAction

def baseTheta : List (List ℤ) := parseRows ore4BaseStr
def denominator : List ℤ := (parseRows ore4SStr).headD []

private def numerators := parseRows ore4NStr
private def frames : List (List (List ℤ)) :=
  (List.range (ore4m+1)).foldl (fun acc _ => acc ++ [thetaMul (acc.getLastD [])]) [baseTheta]
private def multiplier : List (List ℤ) :=
  (List.range (ore4m+1)).map fun j => pmul (numerators.getD j []) (ppow denominator j)

private theorem dimensions :
    type4Q.length=25 ∧ (∀ k : Fin 25, (type4Q.getD k []).length ≤ 6) ∧
    (∀ j : Fin 19, (frames.getD j []).length ≤ 25 ∧
      frames.getD j [] = (thetaMul^[j.val]) baseTheta) := by native_decide

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

private theorem coefficient (check : ore4_check=true) (x : A) (k : ℕ) (hk : k<25) :
    val x denominator ^ 19 * val x (type4Q.getD k []) =
      ∑ j ∈ range 19, val x (multiplier.getD j []) * val x ((frames.getD j []).getD k []) := by
  have hin : k∈List.range (max type4Q.length (frames.getLastD []).length) :=
    List.mem_range.mpr (lt_of_lt_of_le (dimensions.1 ▸ hk) (le_max_left _ _))
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 k hin
  change pIsZero (psub (pmul (ppow denominator 19) (type4Q.getD k []))
    ((List.range 19).foldl (fun acc j => padd acc (pmul (multiplier.getD j [])
      ((frames.getD j []).getD k []))) []))=true at h
  have e := val_zero x h
  rw [psub, val_add, val_scale, val_mul, val_pow, val_sum, list_range_sum] at e
  simp only [val_nil, zero_add, Int.cast_neg, Int.cast_one, neg_one_mul, val_mul] at e
  linear_combination e

private theorem frame_action (P : ClosedPeriod K A) (φ : A) (j : ℕ) (hj : j<19) :
    (∑ k∈range 25, val (P.t:A) ((frames.getD j []).getD k []) * P.theta^[k] φ) =
      P.theta^[j] (action P baseTheta φ) := by
  have dh := dimensions.2.2 (⟨j,hj⟩ : Fin 19)
  have hpad := sum_padded (fun k => val (P.t:A) ((frames.getD j []).getD k []) * P.theta^[k] φ)
    _ 25 dh.1 (by intro k hk; rw [List.getD_eq_default _ _ hk, val_nil, zero_mul])
  change _ = action P (frames.getD j []) φ at hpad
  rw [hpad, dh.2]
  have it (q : ℕ) : action P ((thetaMul^[q]) baseTheta) φ = P.theta^[q] (action P baseTheta φ) := by
    induction q with
    | zero => rfl
    | succ q ih => rw [Function.iterate_succ_apply', theta_action, ih, Function.iterate_succ_apply']
  exact it j

/-- The actual archived Ore identity as an equality of actions on any amplitude. -/
theorem compression_action (check : ore4_check=true) (P : ClosedPeriod K A) (φ : A) :
    val (P.t:A) denominator ^ 19 * action P type4Q φ =
      ∑ j ∈ range 19, val (P.t:A) (multiplier.getD j []) * P.theta^[j] (action P baseTheta φ) := by
  unfold action
  rw [dimensions.1, mul_sum]
  calc
    _ = ∑ k∈range 25, (∑ j∈range 19, val (P.t:A) (multiplier.getD j []) *
        val (P.t:A) ((frames.getD j []).getD k [])) * P.theta^[k] φ := by
      refine sum_congr rfl fun k hk => ?_
      rw [← mul_assoc, coefficient check _ _ (mem_range.mp hk)]
    _ = ∑ j∈range 19, val (P.t:A) (multiplier.getD j []) *
        ∑ k∈range 25, val (P.t:A) ((frames.getD j []).getD k []) * P.theta^[k] φ := by
      simp only [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      rw [frame_action _ _ _ (mem_range.mp hj)]
      rfl

private lemma val_reverse (x:A) (a:List ℤ) (ha : a.length ≤ 6) :
    val x a = ∑ j : Fin 6, (a.getD (5-j.val) 0:A)*x^(5-j.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (a.getD (5-j) 0:A)*x^(5-j))]
  have e := sum_range_reflect (fun j => (a.getD j 0:A)*x^j) 6
  change (∑ j∈range 6, (a.getD (5-j) 0:A)*x^(5-j)) = _ at e
  rw [e, val_range]
  exact (sum_padded _ _ _ ha (by intro i hi; rw [List.getD_eq_default _ _ hi]; simp)).symm

lemma forward_action (P : ClosedPeriod K A) (φ : A) :
    action P type4Q φ = ∑ j : Fin 6, ∑ k : Fin type4Q.length,
      (((type4Q.getD k []).getD (5-j.val) 0 : ℤ):A) *
      (((P.t^((5-j.val:ℕ):ℤ):Aˣ):A)*P.theta^[k.val] φ) := by
  rw [sum_comm]
  unfold action
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  have hk : k.val<25 := dimensions.1 ▸ k.isLt
  rw [val_reverse (P.t:A) _ (dimensions.2.1 ⟨k.val,hk⟩), sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp [mul_assoc]

/-- Compression preserves transverse exactness because the parameter polynomial factors
are constant under dx and dy. Invertibility is required only for the actual denominator
on the chosen regular domain. -/
theorem base_exact_implies_compressed (check : ore4_check=true) (P : ClosedPeriod K A) (φ : A)
    (hx : Function.Commute P.theta P.dx) (hy : Function.Commute P.theta P.dy)
    (unitS : IsUnit (val (P.t:A) denominator)) (hbase : Exact P (action P baseTheta φ)) :
    type4_exact P φ := by
  have scaled : Exact P (val (P.t:A) denominator ^ 19 * action P type4Q φ) := by
    rw [compression_action check]
    apply exact_sum
    intro j _
    exact exact_scale P (exact_iter P _ hbase hx hy j) _
      (val_constant P.dx _ P.dx_t _) (val_constant P.dy _ P.dy_t _)
  have horizontal (D:Derivation K A A) (hd:D (P.t:A)=0) :
      D (val (P.t:A) denominator ^ 19) = 0 := by
    rw [D.leibniz_pow, val_constant D _ hd]; simp
  have complete := exact_cancel P _ _ (unitS.pow 19) (horizontal P.dx P.dx_t) (horizontal P.dy P.dy_t) scaled
  rw [forward_action] at complete
  exact complete

end P10_A264947.Type4
