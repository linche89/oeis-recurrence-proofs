import P10_A264947.Type4RegularExact

/-! Ordinary derivatives, falling factorials in the Euler derivation, and
columnwise conversion of integer polynomial coefficient tables. -/
namespace P10_A264947.OrdinaryEulerBridge
open Checks EulerAction Mellin Finset Type4.Hermite

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Ordered action of (Θ−k+1)⋯(Θ−1)Θ, with the zeroth action the identity. -/
def falling (P : ClosedPeriod K F) (f : F) : ℕ → F
  | 0 => f
  | k+1 => P.theta (falling P f k) - (k:F)*falling P f k

private theorem weight_derivative (P : ClosedPeriod K F) (D : Derivation K F F)
    (hθ : ∀ b, P.theta b=(P.t:F)*D b) (f : F) (k : ℕ) :
    P.theta ((P.t:F)^k*D^[k] f) = (k:F)*((P.t:F)^k*D^[k] f) + (P.t:F)^(k+1)*D^[k+1] f := by
  have ht (j : ℕ) : P.theta ((P.t:F)^j) = (j:F)*(P.t:F)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [pow_succ,Derivation.leibniz,smul_eq_mul,P.theta_t,ih,Nat.cast_succ]
      ring
  simp only [Derivation.leibniz,smul_eq_mul,ht,hθ (D^[k] f),pow_succ,Function.iterate_succ_apply']
  ring

theorem falling_eq (P : ClosedPeriod K F) (D : Derivation K F F)
    (hθ : ∀ b, P.theta b=(P.t:F)*D b) (f : F) (k : ℕ) :
    falling P f k = (P.t:F)^k * D^[k] f := by
  induction k with
  | zero => simp [falling]
  | succ k ih => rw [falling,ih,weight_derivative P D hθ]; ring

private theorem stirling_step (W : ℕ → F) {j d : ℕ} (hjd : j<d) :
    (∑ k∈range (d+1), (Nat.stirlingSecond j k:F)*((k:F)*W k + W (k+1))) =
      ∑ k∈range (d+1), (Nat.stirlingSecond (j+1) k:F)*W k := by
  let U (k : ℕ) := (Nat.stirlingSecond j k:F)*((k:F)*W k)
  let V (k : ℕ) := (Nat.stirlingSecond j k:F)*W (k+1)
  have hU : U 0=0 := by simp [U]
  have hV : V d=0 := by simp [V,Nat.stirlingSecond_eq_zero_of_lt hjd]
  calc
    _ = (∑ k∈range (d+1), U k) + ∑ k∈range (d+1), V k := by simp only [U,V,mul_add,sum_add_distrib]
    _ = (∑ k∈range d, U (k+1)) + ∑ k∈range d, V k := by
      rw [sum_range_succ' U, sum_range_succ V, hU, hV, add_zero, add_zero]
    _ = ∑ k∈range d, (Nat.stirlingSecond (j+1) (k+1):F)*W (k+1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      simp [U,V,Nat.stirlingSecond_succ_succ]
      ring
    _ = _ := by rw [sum_range_succ' (fun k => (Nat.stirlingSecond (j+1) k:F)*W k)]; simp

theorem euler_expansion (P : ClosedPeriod K F) (D : Derivation K F F)
    (hθ : ∀ b, P.theta b=(P.t:F)*D b) (f : F) (d j : ℕ) (hj : j≤d) :
    P.theta^[j] f = ∑ k∈range (d+1), (Nat.stirlingSecond j k:F)*((P.t:F)^k*D^[k] f) := by
  induction j with
  | zero => rw [sum_range_succ']; simp [Nat.stirlingSecond]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), map_sum]
    calc
      _ = ∑ k∈range (d+1), (Nat.stirlingSecond j k:F) *
          ((k:F)*((P.t:F)^k*D^[k] f) + ((P.t:F)^(k+1)*D^[k+1] f)) := by
        apply sum_congr rfl
        intro k _
        simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_natCast,
          mul_zero, add_zero, weight_derivative P D hθ]
      _ = _ := stirling_step (fun k => (P.t:F)^k*D^[k] f) (by omega)

private def columnPolynomial (d k : ℕ) (base : List (List ℤ)) : List ℤ :=
  (List.range (d+1)).foldl (fun acc j => padd acc (pscale (Nat.stirlingSecond j k : ℤ) (base.getD j []))) []

/-- Check tᵏ times the kth Stirling column against tᵐ times the kth ordinary row.
Both tables are indexed by ascending derivative order. -/
def columnCheck (d m : ℕ) (base ordinary : List (List ℤ)) : Bool :=
  decide (base.length ≤ d+1 ∧ ordinary.length ≤ d+1) &&
  (List.range (d+1)).all fun k => pIsZero (psub (pmul (ppow [0,1] k) (columnPolynomial d k base))
    (pmul (ppow [0,1] m) (ordinary.getD k [])))

private theorem checked_column (d m : ℕ) (base ordinary : List (List ℤ))
    (h : columnCheck d m base ordinary = true) (x : F) (k : ℕ) (hk : k<d+1) :
    x^k * (∑ j∈range (d+1), (Nat.stirlingSecond j k:F)*val x (base.getD j [])) =
      x^m * val x (ordinary.getD k []) := by
  have chk := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 k (List.mem_range.mpr hk)
  have he := val_zero x chk
  rw [psub, val_add, val_scale, val_mul, val_mul, val_pow, val_pow, columnPolynomial,
    val_sum,list_range_sum] at he
  simp only [val_cons,val_nil,Int.cast_zero,Int.cast_one,mul_zero,add_zero,mul_one,zero_add,
    Int.cast_neg,neg_one_mul,val_scale,Int.cast_natCast] at he
  linear_combination he

private theorem action_of_columns (P : ClosedPeriod K F) (D : Derivation K F F)
    (hθ : ∀ b, P.theta b=(P.t:F)*D b) (f : F) (d : ℕ) (base ordinary : List (List ℤ))
    (hlen : base.length≤d+1) (c : F)
    (cols : ∀ k < d+1, (P.t:F)^k * (∑ j∈range (d+1), (Nat.stirlingSecond j k:F)*val (P.t:F) (base.getD j [])) =
      c * val (P.t:F) (ordinary.getD k [])) :
    action P base f = c * ∑ k : Fin (d+1), val (P.t:F) (ordinary.getD k.val [])*D^[k.val] f := by
  let L (j : ℕ) := val (P.t:F) (base.getD j [])
  let O (k : ℕ) := val (P.t:F) (ordinary.getD k [])
  rw [Fin.sum_univ_eq_sum_range (fun k => O k*D^[k] f)]
  change (∑ j∈range base.length, L j*P.theta^[j] f) = _
  rw [← sum_padded (fun j => L j*P.theta^[j] f) base.length (d+1) hlen
    (by
      intro j hj
      change val (P.t:F) (base.getD j []) * P.theta^[j] f = 0
      rw [List.getD_eq_default _ _ hj, val_nil, zero_mul])]
  calc
    _ = ∑ j∈range (d+1), ∑ k∈range (d+1), L j*((Nat.stirlingSecond j k:F)*((P.t:F)^k*D^[k] f)) := by
      apply sum_congr rfl
      intro j hj
      rw [euler_expansion P D hθ f d j (by simpa using Nat.le_of_lt_succ (mem_range.mp hj)),mul_sum]
    _ = ∑ k∈range (d+1), ((P.t:F)^k *
        (∑ j∈range (d+1), (Nat.stirlingSecond j k:F)*L j))*D^[k] f := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [show (P.t:F)^k*(∑ j∈range (d+1), (Nat.stirlingSecond j k:F)*L j)=c*O k from cols k (mem_range.mp hk)]
      ring

/-- A regular t-dependent scalar converts the archived ordinary relation into
the primitive Euler action while keeping both transverse primitives in S. -/
theorem exact_of_columns (S : Subalgebra K F) (P : ClosedPeriod K F) (D : Derivation K F F)
    (hθ : ∀ b, P.theta b=(P.t:F)*D b) (f : F) (d : ℕ) (base ordinary : List (List ℤ))
    (hlen : base.length≤d+1) (c : F) (hc : c ∈ S) (hx : P.dx c=0) (hy : P.dy c=0)
    (cols : ∀ k < d+1, (P.t:F)^k*(∑ j∈range (d+1), (Nat.stirlingSecond j k:F)*val (P.t:F) (base.getD j [])) =
      c*val (P.t:F) (ordinary.getD k []))
    (h : ExactIn S P (∑ k : Fin (d+1), val (P.t:F) (ordinary.getD k.val [])*D^[k.val] f)) :
    ExactIn S P (action P base f) := by
  rw [action_of_columns P D hθ f d base ordinary hlen c cols]
  exact scaled_exact h hc hx hy

/-- If the primitive table was obtained by dividing the raw Euler operator
by g(t), only its inverse at the regular point is needed in the subalgebra. -/
theorem exact_of_cleared_columns (S : Subalgebra K F) (P : ClosedPeriod K F) (D : Derivation K F F)
    (hθ : ∀ b, P.theta b=(P.t:F)*D b) (f : F) (d m : ℕ) (base ordinary : List (List ℤ))
    (hlen : base.length≤d+1) (ht : (P.t:F) ∈ S) (g : F) (hg : g ≠ 0) (hi : g⁻¹ ∈ S)
    (hx : P.dx g=0) (hy : P.dy g=0)
    (cols : ∀ k<d+1, g*((P.t:F)^k*(∑ j∈range (d+1), (Nat.stirlingSecond j k:F)*val (P.t:F) (base.getD j []))) =
      (P.t:F)^m*val (P.t:F) (ordinary.getD k []))
    (h : ExactIn S P (∑ k : Fin (d+1), val (P.t:F) (ordinary.getD k.val [])*D^[k.val] f)) :
    ExactIn S P (action P base f) := by
  have constant (d' : Derivation K F F) (hd : d' (P.t:F)=0) (hgd : d' g=0) :
      d' ((P.t:F)^m*g⁻¹) = 0 := by
    simp [Derivation.leibniz,Derivation.leibniz_inv,Derivation.leibniz_pow,hd,hgd,smul_eq_mul]
  apply exact_of_columns S P D hθ f d base ordinary hlen ((P.t:F)^m*g⁻¹)
    (S.mul_mem (S.pow_mem ht m) hi) (constant _ P.dx_t hx) (constant _ P.dy_t hy) _ h
  intro k hk
  have he := congrArg (g⁻¹ * ·) (cols k hk)
  rw [← mul_assoc,inv_mul_cancel₀ hg,one_mul] at he
  rw [he]
  ring

theorem exact_of_check (d m : ℕ) (base ordinary : List (List ℤ)) (chk : columnCheck d m base ordinary=true)
    (S : Subalgebra K F) (P : ClosedPeriod K F) (D : Derivation K F F)
    (hθ : ∀ b, P.theta b=(P.t:F)*D b) (ht : (P.t:F) ∈ S) (f : F)
    (h : ExactIn S P (∑ k : Fin (d+1), val (P.t:F) (ordinary.getD k.val [])*D^[k.val] f)) :
    ExactIn S P (action P base f) := by
  exact exact_of_columns S P D hθ f d base ordinary (of_decide_eq_true (Bool.and_eq_true_iff.mp chk).1).1
    _ (S.pow_mem ht m) (by simp [P.dx_t]) (by simp [P.dy_t])
    (checked_column d m base ordinary chk _) h

end P10_A264947.OrdinaryEulerBridge
