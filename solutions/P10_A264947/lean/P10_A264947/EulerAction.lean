import P10_A264947.MellinType4
import Mathlib.Algebra.BigOperators.Intervals

namespace P10_A264947.EulerAction
open Finset Checks Mellin
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

def val {R : Type*} [CommRing R] (x : R) (p : List ℤ) : R :=
  p.foldr (fun (a:ℤ) (b:R) => (a:R)+x*b) 0

section Rows
variable {R : Type*} [CommRing R]
@[simp] theorem val_nil (x:R) : val x [] = 0 := rfl
theorem val_cons (x:R) (a:ℤ) (p:List ℤ) : val x (a::p) = (a:R)+x*val x p := rfl

theorem val_add (x:R) (a b:List ℤ) : val x (padd a b)=val x a+val x b := by
  induction a generalizing b with
  | nil => simp [padd]
  | cons c a ih =>
    cases b with
    | nil => simp [padd]
    | cons e b => rw [padd,val_cons, val_cons, val_cons, ih, Int.cast_add]; ring

theorem val_scale (x:R) (c:ℤ) (a:List ℤ) : val x (pscale c a)=(c:R)*val x a := by
  induction a with
  | nil => simp [pscale]
  | cons e a ih =>
    change ((c*e:ℤ):R)+x*val x (pscale c a)=(c:R)*((e:R)+x*val x a)
    rw [ih,Int.cast_mul]; ring

theorem val_mul (x:R) (a b:List ℤ) : val x (pmul a b)=val x a*val x b := by
  induction a with
  | nil => simp [pmul]
  | cons c a ih => rw [pmul,val_add,val_scale,val_cons,val_cons,ih];push_cast;ring

theorem val_pow (x:R) (a:List ℤ) (k:ℕ) : val x (ppow a k)=(val x a)^k := by
  induction k with
  | zero => simp [ppow,val_cons]
  | succ k ih => rw [ppow,val_mul,ih,pow_succ]

theorem val_zero (x:R) {a : List ℤ} (h:pIsZero a=true) : val x a=0 := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    have hh : e=0 ∧ pIsZero a=true := by simpa [pIsZero] using h
    rw [val_cons,hh.1,ih hh.2];simp

theorem val_sum (x:R) (l : List ℕ) (a : List ℤ) (f:ℕ→List ℤ) :
    val x (l.foldl (fun acc k => padd acc (f k)) a) = val x a + (l.map fun k => val x (f k)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp [val_add, ih, add_assoc]

theorem list_range_sum (f : ℕ→R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

theorem val_range (x:R) (p:List ℤ) : val x p = ∑ i ∈ range p.length, (p.getD i 0 : R)*x^i := by
  induction p with
  | nil => simp
  | cons c p ih =>
    rw [val_cons, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_succ, pow_zero, mul_one, ← mul_assoc,
      ← sum_mul, ← ih]; ring

theorem sum_padded (f:ℕ→R) (m n:ℕ) (hm:m ≤ n) (hz:∀ i, m ≤ i → f i=0) :
    (∑ i∈range n,f i) = ∑ i∈range m,f i :=
  (sum_subset (range_mono hm) fun i _ hi => hz i (Nat.not_lt.mp (mem_range.not.mp hi))).symm
end Rows

/-- Applying a table whose kth row multiplies the kth Euler derivative. -/
noncomputable def action (P : ClosedPeriod K A) (op : List (List ℤ)) (φ : A) : A :=
  ∑ k ∈ range op.length, val (P.t:A) (op.getD k []) * P.theta^[k] φ

private def weighted (b : ℕ) (l : List ℤ) := l.mapIdx fun k c => ((b+k:ℕ):ℤ)*c

private lemma weighted_cons (b : ℕ) (c : ℤ) (p : List ℤ) :
    weighted b (c::p) = ((b:ℤ)*c)::weighted (b+1) p := by
  simp only [weighted, List.mapIdx_cons, Nat.add_zero]
  congr 2
  funext i
  rw [show b+(i+1)=b+1+i by omega]

private theorem weighted_eval (P : ClosedPeriod K A) (p : List ℤ) (b : ℕ) :
    val (P.t:A) (weighted b p) = (b:A)*val (P.t:A) p + P.theta (val (P.t:A) p) := by
  induction p generalizing b with
  | nil => simp [weighted]
  | cons c p ih =>
    rw [weighted_cons, val_cons, val_cons, ih, map_add, Derivation.leibniz, P.theta_t,
      Derivation.map_intCast]
    simp only [smul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_one]; ring

theorem ptheta_eval (P : ClosedPeriod K A) (p : List ℤ) :
    val (P.t:A) (ptheta p) = P.theta (val (P.t:A) p) := by
  simpa [weighted, ptheta] using weighted_eval P p 0

theorem theta_action (P : ClosedPeriod K A) (op : List (List ℤ)) (φ : A) :
    action P (thetaMul op) φ = P.theta (action P op φ) := by
  let v (k:ℕ) := val (P.t:A) (op.getD k [])
  let w (k:ℕ) := P.theta^[k] φ
  have row (k : ℕ) (hk : k∈range (op.length+1)) :
      val (P.t:A) ((thetaMul op).getD k []) = P.theta (v k)+(if k=0 then 0 else v (k-1)) := by
    have h := mem_range.mp hk
    rw [List.getD_eq_getElem _ _ (by simpa [thetaMul] using h)]
    simp only [thetaMul, List.getElem_map, List.getElem_range, val_add, ptheta_eval]
    split_ifs <;> rfl
  have vw (k : ℕ) : P.theta (v k * w k) = P.theta (v k)*w k + v k*w (k+1) := by
    rw [Derivation.leibniz]
    change v k * P.theta (w k) + w k * P.theta (v k) = _
    rw [show w (k+1) = P.theta (w k) from Function.iterate_succ_apply' _ _ _]
    ring
  have tail : v op.length=0 := by simp [v]
  unfold action
  change _ = P.theta (∑ k∈range op.length,v k*w k)
  rw [map_sum]
  simp only [vw, sum_add_distrib]
  have len : (thetaMul op).length=op.length+1 := by simp [thetaMul]
  rw [len, sum_congr rfl (fun k hk => congrArg (fun x:A => x*w k) (row k hk))]
  simp only [add_mul, sum_add_distrib]
  congr 1
  · rw [sum_range_succ, tail]; simp
  · rw [sum_range_succ']; simp

theorem val_constant (D:Derivation K A A) (x:A) (hx:D x=0) (p : List ℤ) : D (val x p)=0 := by
  induction p with
  | nil => simp
  | cons c p ih => rw [val_cons, map_add, Derivation.leibniz, Derivation.map_intCast, hx, ih]; simp

def Exact (P : ClosedPeriod K A) (f : A) : Prop := ∃ x y, f=P.dx x+P.dy y

theorem exact_scale (P : ClosedPeriod K A) {f : A} (hf:Exact P f) (a : A)
    (hx:P.dx a=0) (hy:P.dy a=0) : Exact P (a*f) := by
  obtain ⟨x,y,rfl⟩ := hf
  refine ⟨a*x,a*y,?_⟩
  rw [Derivation.leibniz, Derivation.leibniz, hx,hy]; simp [smul_eq_mul,mul_add]

theorem exact_sum (P : ClosedPeriod K A) (m : ℕ) (f : ℕ→A) (h:∀j < m,Exact P (f j)) :
    Exact P (∑j∈range m,f j) := by
  induction m with
  | zero => exact ⟨0,0,by simp⟩
  | succ m ih =>
    obtain ⟨x,y,h1⟩ := ih (fun j hj=>h j (by omega))
    obtain ⟨u,v,h2⟩ := h m (by omega)
    exact ⟨x+u,y+v,by rw [sum_range_succ,h1,h2,map_add,map_add]; ring⟩

theorem exact_iter (P : ClosedPeriod K A) (f : A) (hf:Exact P f)
    (hx : Function.Commute P.theta P.dx) (hy : Function.Commute P.theta P.dy) (j : ℕ) :
    Exact P (P.theta^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    obtain ⟨x,y,h⟩ := ih
    rw [Function.iterate_succ_apply', h, map_add]
    exact ⟨P.theta x,P.theta y,by rw [hx x, hy y]⟩

theorem exact_cancel (P : ClosedPeriod K A) (f a : A) (ha : IsUnit a)
    (hx:P.dx a=0) (hy:P.dy a=0) (h:Exact P (a*f)) : Exact P f := by
  obtain ⟨u,rfl⟩ := ha
  have inv0 (D:Derivation K A A) (hd:D (u:A)=0) : D ((u⁻¹:Aˣ):A)=0 := by
    have e := D.leibniz_of_mul_eq_one u.inv_val
    simpa [hd] using e
  have e := exact_scale P h ((u⁻¹:Aˣ):A) (inv0 P.dx hx) (inv0 P.dy hy)
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using e

end P10_A264947.EulerAction
