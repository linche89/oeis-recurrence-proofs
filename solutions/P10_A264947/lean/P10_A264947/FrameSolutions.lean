import P10_A264947.PairFrame
import P10_A264947.OreCertificate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

namespace P10_A264947.Actual41

open Finset

private def coef (op : List (List ℤ)) (n j : ℕ) : ℚ := (evalRow (op.getD j []) n : ℚ)

private lemma nonzero_after {row : List ℤ}
    (hs : (translate 4 row).isEmpty = false ∧ (translate 4 row).all (· > 0) = true)
    (n : ℕ) (hn : 4 ≤ n) : evalRow row n ≠ 0 := by
  let x : ℤ := (n : ℤ)-4
  have hx : 0 ≤ x := by dsimp [x]; omega
  rw [show (n : ℤ) = x+4 by dsimp [x]; ring, ← eval_translate]
  cases he : translate 4 row with
  | nil => simp [he] at hs
  | cons c cs =>
    rw [he] at hs
    have hp : ∀ k ∈ c::cs, 0<k := by simpa using hs.2
    exact ne_of_gt (add_pos_of_pos_of_nonneg (hp c (by simp)) (mul_nonneg hx
      (eval_nonneg x hx cs (fun k hk => hp k (by simp [hk])))))

private theorem pair_shape : pairRows.length = 28+1 := by native_decide
private theorem kernel_shape : kernelRows.length = 20+1 := by native_decide
private theorem pair_shift_sign : (translate 4 (pairRows.getD 28 [])).isEmpty = false ∧
    (translate 4 (pairRows.getD 28 [])).all (· > 0) = true := by native_decide
private theorem kernel_shift_sign : (translate 4 (kernelRows.getD 20 [])).isEmpty = false ∧
    (translate 4 (kernelRows.getD 20 [])).all (· > 0) = true := by native_decide

theorem pair_leading_ne (n : ℕ) (hn : 4 ≤ n) : evalRow (pairRows.getD 28 []) n ≠ 0 :=
  nonzero_after pair_shift_sign n hn
theorem kernel_leading_ne (n : ℕ) (hn : 4 ≤ n) : evalRow (kernelRows.getD 20 []) n ≠ 0 :=
  nonzero_after kernel_shift_sign n hn

/-- Solve for the last coordinate of one recurrence window. -/
private theorem next_of_solution {d : ℕ} {op : List (List ℤ)} {u : ℕ → ℚ}
    (hl : op.length = d+1) (hu : Ore.Satisfies op u) (t : ℕ)
    (hn : coef op (4+t) d ≠ 0) :
    u (4+t+d) = -(∑ k : Fin d, coef op (4+t) k * u (4+t+k)) / coef op (4+t) d := by
  have h := hu (4+t) (by omega)
  change (∑ k ∈ range op.length, coef op (4+t) k * u (4+t+k)) = 0 at h
  rw [hl,sum_range_succ] at h
  apply (eq_div_iff hn).mpr
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => coef op (4+t) k * u (4+t+k)) d]
  linear_combination h

private lemma frame_size (d : ℕ) (op : List (List ℤ)) (m : ℕ) :
    (frameRows d op m).size = d+m := by
  induction m with
  | zero => simp [frameRows]
  | succ m ih => simp [frameRows, ih, Nat.add_assoc]

private lemma combine_rows {d : ℕ} (c v : Fin d → ℚ) (M : Fin d → Fin d → ℚ) (z : ℚ) :
    (∑ j, (-(∑ k, c k*M k j)/z)*v j) = -(∑ k, c k*(∑ j, M k j*v j))/z := by
  simp only [div_mul_eq_mul_div, neg_mul, sum_mul, mul_sum, mul_assoc, ←sum_div, ←sum_neg_distrib]
  rw [sum_comm]

private theorem frame_value {d : ℕ} {op : List (List ℤ)} {u : ℕ → ℚ}
    (hl : op.length = d+1) (hn : ∀ n≥4, coef op n d ≠ 0) (hu : Ore.Satisfies op u)
    (m i : ℕ) (hi : i<d+m) :
    (∑ j : Fin d, ((frameRows d op m)[i]!)[j.val]! * u (4+j)) = u (4+i) := by
  induction m generalizing i with
  | zero =>
    have h : i<d := by omega
    simp [frameRows, getElem!_pos, h, show ∀ j : Fin d, (⟨i,h⟩ : Fin d)=j ↔ j=⟨i,h⟩ from fun _ => eq_comm,
      ite_mul]
  | succ m ih =>
    let prev := frameRows d op m
    have size : prev.size = d+m := frame_size _ _ _
    let cs := (op.map (fun row => (evalRow row (4+m) : ℚ))).toArray
    have cval (k : ℕ) (hk : k≤d) : cs[k]! = coef op (4+m) k := by
      have he : k<op.length := by omega
      simp [cs,coef,getElem!_pos,he]
    let newRow := Array.ofFn (fun j : Fin d =>
      -(∑ k : Fin d, cs[k.val]! * (prev[m+k.val]!)[j.val]!) / cs[d]!)
    change (∑ j : Fin d, ((prev.push newRow)[i]!)[j.val]! * u (4+j)) = _
    have hp : i < (prev.push newRow).size := by simp [size];omega
    rw [getElem!_pos (prev.push newRow) i hp]
    by_cases old : i<d+m
    · have hs : i<prev.size := by omega
      rw [Array.getElem_push_lt hs, ← getElem!_pos prev i hs]
      exact ih i old
    · have eq : i=prev.size := by omega
      subst i
      rw [Array.getElem_push_eq]
      have hrow (j : Fin d) : newRow[j.val]! =
          -(∑ k : Fin d, coef op (4+m) k * (prev[m+k.val]!)[j.val]!) / coef op (4+m) d := by
        simp [newRow,cval,j.isLt,getElem!_pos]
      simp_rw [hrow]
      rw [combine_rows]
      have hval (k : Fin d) : (∑ j : Fin d, (prev[m+k.val]!)[j.val]! * u (4+j)) = u (4+m+k) := by
        simpa only [Nat.add_assoc] using ih (m+k.val) (by omega)
      simp_rw [hval]
      rw [size, show 4+(d+m) = 4+m+d by omega]
      exact (next_of_solution hl hu m (hn _ (by omega))).symm


/-- Every order-28 solution on the nonsingular tail is represented by its 28
values at 4,...,31, even for observations beyond the precomputed frame. -/
theorem pairFrame_of_solution (u : ℕ → ℚ) (hu : Ore.Satisfies pairRows u) (k : ℕ) (hk : 4≤k) :
    pairFrame k (fun j => u (4+j)) = u k := by
  change covector (pairCoeff k) _ = _
  rw [covector_apply]
  have hn (n : ℕ) (h : 4≤n) : coef pairRows n 28 ≠ 0 := by
    unfold coef
    exact_mod_cast pair_leading_ne n h
  by_cases hc : k-4<49
  · simp only [pairCoeff,if_pos hc,pairStart]
    simpa only [show 4+(k-4)=k by omega] using frame_value pair_shape hn hu 21 (k-4) (by omega)
  · simp only [pairCoeff,if_neg hc]
    simpa only [show 4+(k-4)=k by omega] using
      frame_value pair_shape hn hu (k-4+1-28) (k-4) (by omega)

/-- Extend arbitrary initial coordinates by a forward recurrence. -/
private noncomputable def generated (d : ℕ) (op : List (List ℤ)) (v : Fin d → ℚ) (t : ℕ) : ℚ :=
  if h : t<d then v ⟨t,h⟩ else
    -(∑ k : Fin d, coef op (4+(t-d)) k * generated d op v (t-d+k)) / coef op (4+(t-d)) d
termination_by t
decreasing_by have := k.isLt; omega

private noncomputable def fromInitial (d : ℕ) (op : List (List ℤ)) (v : Fin d → ℚ) (n : ℕ) : ℚ :=
  generated d op v (n-4)

private theorem fromInitial_base {d : ℕ} (op : List (List ℤ)) (v : Fin d → ℚ) (j : Fin d) :
    fromInitial d op v (4+j) = v j := by
  unfold fromInitial
  rw [show 4+j.val-4=j.val by omega,generated,dif_pos j.isLt]

private theorem fromInitial_solves {d : ℕ} {op : List (List ℤ)}
    (hl : op.length = d+1) (hn : ∀ n≥4, coef op n d ≠ 0) (v : Fin d → ℚ) :
    Ore.Satisfies op (fromInitial d op v) := by
  intro n h4
  change (∑ k ∈ range op.length, coef op n k * fromInitial d op v (n+k)) = 0
  rw [hl,sum_range_succ]
  have hs : fromInitial d op v (n+d) =
      -(∑ k : Fin d, coef op n k * fromInitial d op v (n+k)) / coef op n d := by
    unfold fromInitial
    nth_rw 1 [generated]
    rw [dif_neg (by omega)]
    simp only [Nat.sub_add_comm h4,Nat.add_sub_cancel,show 4+(n-4)=n by omega]
  rw [hs,Fin.sum_univ_eq_sum_range (fun k : ℕ => coef op n k * fromInitial d op v (n+k)) d]
  field_simp [hn n h4]
  ring

private theorem kernel_state (v : Fin 20 → ℚ) :
    kernelFrame v = fun i : Fin 28 => fromInitial 20 kernelRows v (4+i.val) := by
  have hn (n : ℕ) (h : 4≤n) : coef kernelRows n 20 ≠ 0 := by
    unfold coef
    exact_mod_cast kernel_leading_ne n h
  have hu := fromInitial_solves kernel_shape hn v
  funext i
  change covector (kernelCoeff i) v = _
  rw [covector_apply]
  by_cases h : i.val < 20
  · have eqj (j : Fin 20) : i.val = j.val ↔ j = ⟨i.val,h⟩ := by
      rw [Fin.ext_iff]; exact eq_comm
    simp [kernelCoeff,h,eqj,ite_mul,
      fromInitial_base kernelRows v (⟨i.val,h⟩ : Fin 20)]
  · have hh := frame_value kernel_shape hn hu 8 i.val (by omega)
    simpa only [kernelCoeff, if_neg h, kernelStart, fromInitial_base] using hh

/-- Right divisibility sends a solution of the order-20 factor to a pair
solution with zero order-41 residual. The archived initial 28-dimensional
state gives this same solution at every later index. -/
theorem kernelFrame_annihilated
    (hpair : ∀ u, Ore.Satisfies kernelRows u → Ore.Satisfies pairRows u)
    (hres : ∀ u, Ore.Satisfies kernelRows u → ∀ n ≥ 4, residualQ u n=0) :
    ∀ n ≥ 4, LinearMap.range kernelFrame ≤ LinearMap.ker (observation pairFrame n) := by
  intro n hn w hw
  obtain ⟨v,rfl⟩ := hw
  apply LinearMap.mem_ker.mpr
  rw [observation_apply,kernel_state]
  let u := fromInitial 20 kernelRows v
  have hk (m : ℕ) (hm : 4≤m) : coef kernelRows m 20 ≠ 0 := by
    unfold coef
    exact_mod_cast kernel_leading_ne m hm
  have hu : Ore.Satisfies kernelRows u := fromInitial_solves kernel_shape hk v
  calc
    _ = residualQ u n := by
      apply sum_congr rfl (fun j _ => ?_)
      exact congrArg (fun z : ℚ => (evalRow (rows.getD j []) n : ℚ) * z)
        (pairFrame_of_solution u (hpair u hu) (n+j) (by omega))
    _ = 0 := hres u hu n hn

end P10_A264947.Actual41
