import P10_A264947.CompactEulerAdaptiveScan
import P10_A264947.CompactEulerScan
import P10_A264947.CompactEulerPolynomial

namespace P10_A264947.CompactEuler.Packed.Adaptive
open Checks EulerAction Mellin P10_A264947.Kronecker

def Input.numAt (C : Input) (k i : ℕ) := num (C.bits k) C.height (C.entry k i)
def Input.carryNum (C : Input) (k i : ℕ) := num (C.bits (k+1)) C.height (C.carry k i)

def Input.resAt (C : Input) : ℕ → ℕ → List ℤ
  | 0,i => initR C.g C.s C.qs C.d i (C.numAt 0 i)
  | k+1,i => stepR C.s C.qs C.d (k+1) (C.resAt k i) (C.numAt (k+1) i)

def Input.numerator (C : Input) (n i : ℕ) := C.numAt (n-1) i
def Input.remainderPoly (C : Input) (n i : ℕ) := C.resAt (n-1) i

theorem Input.entry_jet (C : Input) (k i : ℕ) (hi : i<C.d) :
    JetOK (C.bits k) C.height (C.entry k i) := by
  cases k with
  | zero => rw [C.entry_init i hi]; exact first_jet ..
  | succ k => rw [C.entry_next k i hi]; exact next_jet ..

theorem Input.carry_jet (C : Input) (k i : ℕ) (hi : i<C.d) :
    JetOK (C.bits (k+1)) C.height (C.carry k i) := by
  rw [C.carry_eq k i hi]
  split_ifs with h
  · rw [←h]; exact C.entry_jet k i hi
  · exact rebase_jet ..

theorem Input.carry_values (C : Input) (k i : ℕ) (hi : i<C.d)
    (ok : (C.state (k+1)).ok=true) {A : Type*} [CommRing A] (x : A) :
    val x (C.carryNum k i)=val x (C.numAt k i) ∧
    val x (ptheta (C.carryNum k i))=val x (ptheta (C.numAt k i)) := by
  have localOk := C.carry_ok hi ok
  unfold Input.carryNum Input.numAt
  rw [C.carry_eq k i hi] at localOk ⊢
  split_ifs at localOk ⊢ with h
  · rw [h]; exact ⟨rfl,rfl⟩
  · exact ⟨rebase_num_value _ _ _ _ _ localOk x,rebase_slope_value _ _ _ _ _ localOk x⟩

theorem Input.carry_residual (C : Input) (k i : ℕ) (hi : i<C.d) (p : List ℤ)
    (h : Matches (C.bits k) p (C.entry k i).residual) (ok : (C.state (k+1)).ok=true) :
    Matches (C.bits (k+1)) p (C.carry k i).residual := by
  have localOk := C.carry_ok hi ok
  rw [C.carry_eq k i hi] at localOk ⊢
  split_ifs at localOk ⊢ with he
  · rwa [←he]
  · exact rebase_residual _ _ _ _ _ p h localOk

theorem Input.residual_matches (C : Input) (k i : ℕ) (hi : i<C.d) (ok : (C.state k).ok=true) :
    Matches (C.bits k) (C.resAt k i) (C.entry k i).residual := by
  induction k with
  | zero =>
    rw [Input.resAt,Input.numAt,C.entry_init i hi]
    exact first_residual ..
  | succ k ih =>
    have prev := ih (C.step_ok ok).1
    have retained := C.carry_residual k i hi (C.resAt k i) prev ok
    rw [Input.resAt,Input.numAt,C.entry_next k i hi]
    exact next_residual (C.bits (k+1)) C.height C.d (k+1) C.g C.s C.ls C.qs (C.carried k) i _ retained

private theorem Input.next_equation (C : Input) (k i : ℕ) (hd : 0<C.d) (hi : i<C.d)
    (ok : (C.state (k+1)).ok=true) {A : Type*} [CommRing A] (x : A) :
    val x C.g * val x (C.numAt (k+1) i) =
      val x C.g * val x C.s *
        (val x (ptheta (C.numAt k i)) + (if i=0 then 0 else val x (C.numAt k (i-1)))) -
      (val x C.s * val x (ptheta C.g)+((k+1:ℕ):A)*val x C.g * val x (ptheta C.s))*val x (C.numAt k i) -
      val x (lrow C.ls i)*val x (C.numAt k (C.d-1)) := by
  have valid := C.entry_ok hi ok
  rw [C.entry_next k i hi] at valid
  have step := next_value (C.bits (k+1)) C.height C.d (k+1) C.g C.s C.ls C.qs (C.carried k)
    i hd hi (fun j hj => C.carry_jet k j hj) valid x
  change val x C.g * val x (num (C.bits (k+1)) C.height
      (nextEntry (C.bits (k+1)) C.height C.d (k+1) (C.frame (k+1)) (C.carried k) i)) =
      val x C.g * val x C.s *
        (val x (ptheta (C.carryNum k i)) + (if i=0 then 0 else val x (C.carryNum k (i-1)))) -
      (val x C.s * val x (ptheta C.g)+((k+1:ℕ):A)*val x C.g * val x (ptheta C.s))*val x (C.carryNum k i) -
      val x (lrow C.ls i)*val x (C.carryNum k (C.d-1)) at step
  rw [← C.entry_next k i hi,(C.carry_values k i hi ok x).2,(C.carry_values k i hi ok x).1,
    (C.carry_values k (i-1) (by omega) ok x).1,(C.carry_values k (C.d-1) (by omega) ok x).1] at step
  exact step

/-- A change in packing width is accepted only after the old and new jet and
slope agree and the same polynomial residual matches both encodings. -/
theorem Input.evaluated (C : Input) (T : ℕ) (hd : 0<C.d) (hT : 0<T) (check : C.check T=true)
    {A : Type*} [CommRing A] (x : A) :
    EvaluatedData x C.d T C.g C.s (lrow C.ls) (lrow C.qs) C.numerator C.remainderPoly := by
  have parts : (agrees (C.bits 0) (image (C.bits 0) (C.ls.getD C.d [])) (C.frame 0).lead=true ∧
      (C.state (T-1)).ok=true) ∧ finalZero (C.bits (T-1)) (C.state (T-1)).row=true := by
    simpa only [Input.check,Bool.and_eq_true] using check
  obtain ⟨⟨lead,last⟩,zero⟩ := parts
  refine ⟨hd,hT,leading_check C.g C.s C.ls C.qs C.d lead x,?_,?_,?_,?_,?_⟩
  · intro i hi
    have ok := C.entry_ok hi (C.prior_ok (j:=0) (by omega) last)
    rw [C.entry_init i hi] at ok
    change val x (num (C.bits 0) C.height (C.entry 0 i))=_
    rw [C.entry_init i hi]
    exact first_value _ _ _ _ _ _ _ _ ok x
  · intro i hi
    simp only [Input.remainderPoly,Input.numerator,show 1-1=0 by decide,Input.resAt,initR,val_add,val_mul]
  · intro n hn bound i hi
    obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
    simpa only [Input.numerator,Nat.add_sub_cancel] using
      C.next_equation k i hd hi (C.prior_ok (by omega) last) x
  · intro n hn bound i hi
    obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
    simp only [Input.remainderPoly,Input.numerator,Nat.add_sub_cancel,Input.resAt,stepR,val_add,val_mul]
  · intro i hi
    let row := (C.state (T-1)).row
    have il : i<row.length := by dsimp only [row]; rwa [C.state_length]
    have mem : row.getD i default∈row := by rw [List.getD_eq_getElem _ _ il]; exact List.getElem_mem ..
    have hz := List.all_eq_true.mp zero _ mem
    have z : (row.getD i default).residual.value=0 ∧ (row.getD i default).residual.bound<2^(C.bits (T-1)) := by
      simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using hz
    exact val_zero x (matches_zero (C.residual_matches (T-1) i hi last) z.1 z.2)

theorem regular_action_of_trace {K F : Type*} [Field K] [Field F] [Algebra K F]
    (reg : Subalgebra K F) (P : ClosedPeriod K F)
    (stable : ∀ a∈reg,P.theta a∈reg) (cx : Function.Commute P.theta P.dx)
    (cy : Function.Commute P.theta P.dy) (ht : (P.t:F)∈reg)
    (width : ℕ → ℕ) (height d T : ℕ) (g s : List ℤ) (ls qs : List (List ℤ)) (hd : 0<d) (hT : 0<T)
    (baseLen : ls.length=d+1) (compactLen : qs.length=d+T)
    (check : checkTrace width height d T g s ls qs=true)
    (g0 : val (P.t:F) g≠0) (s0 : val (P.t:F) s≠0)
    (ig : (val (P.t:F) g)⁻¹∈reg) (is' : (val (P.t:F) s)⁻¹∈reg) (φ : F)
    (baseExact : Type4.Hermite.ExactIn reg P (action P ls φ)) :
    Type4.Hermite.ExactIn reg P (action P qs φ) := by
  let C : Input := ⟨width,height,d,g,s,ls,qs⟩
  exact regular_action_exact reg P stable cx cy ht ls qs baseLen compactLen g s _ _
    (C.evaluated T hd hT check (P.t:F)) g0 s0 ig is' φ baseExact

end P10_A264947.CompactEuler.Packed.Adaptive
