import P10_A264947.CompactEulerScan
import P10_A264947.CompactEulerLocal
import P10_A264947.CompactEulerPolynomial

namespace P10_A264947.CompactEuler.Packed
open EulerAction Checks Mellin P10_A264947.Kronecker

private def numAt (bits height d : ℕ) (f : Frame) (k i : ℕ) : List ℤ :=
  num bits height ((checkedState bits height d f k).1.getD i default)

private def remAt (bits height d : ℕ) (g s : List ℤ) (ls qs : List (List ℤ)) : ℕ → ℕ → List ℤ
  | 0,i => initR g s qs d i (numAt bits height d (makeFrame bits g s ls qs) 0 i)
  | k+1,i => stepR s qs d (k+1) (remAt bits height d g s ls qs k i)
      (numAt bits height d (makeFrame bits g s ls qs) (k+1) i)

def traceNumerator (bits height d : ℕ) (g s : List ℤ) (ls qs : List (List ℤ)) (n i : ℕ) : List ℤ :=
  numAt bits height d (makeFrame bits g s ls qs) (n-1) i

def traceRemainder (bits height d : ℕ) (g s : List ℤ) (ls qs : List (List ℤ)) (n i : ℕ) : List ℤ :=
  remAt bits height d g s ls qs (n-1) i

private theorem state_jet (bits height d : ℕ) (f : Frame) (k i : ℕ) (hi : i<d) :
    JetOK bits height ((checkedState bits height d f k).1.getD i default) := by
  cases k with
  | zero => rw [start_at bits height d f i hi]; exact first_jet ..
  | succ k => rw [next_at bits height d f k i hi]; exact next_jet ..

private theorem state_residual (bits height d : ℕ) (g s : List ℤ) (ls qs : List (List ℤ))
    (k i : ℕ) (hi : i<d) :
    Matches bits (remAt bits height d g s ls qs k i)
      ((checkedState bits height d (makeFrame bits g s ls qs) k).1.getD i default).residual := by
  let f := makeFrame bits g s ls qs
  induction k with
  | zero =>
    simp only [remAt,numAt,start_at bits height d (makeFrame bits g s ls qs) i hi]
    exact first_residual ..
  | succ k ih =>
    simp only [remAt,numAt,next_at bits height d (makeFrame bits g s ls qs) k i hi]
    exact next_residual bits height d (k+1) g s ls qs (checkedState bits height d f k).1 i _ ih

/-- A successful scan gives polynomial coefficient equations after evaluation
in any commutative ring. The residual witnesses are proof data and do not
have to be expanded by the numerical scan. -/
theorem evaluatedData_of_trace (bits height d T : ℕ) (g s : List ℤ)
    (ls qs : List (List ℤ)) (hd : 0<d) (hT : 0<T)
    (h : checkTrace bits height d T g s ls qs=true) {A : Type*} [CommRing A] (x : A) :
    EvaluatedData x d T g s (lrow ls) (lrow qs) (traceNumerator bits height d g s ls qs)
      (traceRemainder bits height d g s ls qs) := by
  let f := makeFrame bits g s ls qs
  change (agrees bits (image bits (ls.getD d [])) f.lead &&
    (checkedState bits height d f (T-1)).2 && finalZero bits (checkedState bits height d f (T-1)).1)=true at h
  have parts : (agrees bits (image bits (ls.getD d [])) f.lead=true ∧
      (checkedState bits height d f (T-1)).2=true) ∧
      finalZero bits (checkedState bits height d f (T-1)).1=true := by
    simpa only [Bool.and_eq_true] using h
  obtain ⟨⟨hlead,hok⟩,hzero⟩ := parts
  refine ⟨hd,hT,leading_check g s ls qs d hlead x,?_,?_,?_,?_,?_⟩
  · intro i hi
    have he := entry_ok (k:=T-1) (j:=0) (by omega) hi hok
    rw [start_at bits height d f i hi] at he
    change val x (num bits height ((checkedState bits height d f 0).1.getD i default)) = _
    rw [start_at bits height d f i hi]
    exact first_value bits height d g s ls qs i he x
  · intro i hi
    simp only [traceRemainder,traceNumerator,show 1-1=0 by decide,remAt,initR,val_add,val_mul]
  · intro n hn hlt i hi
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    have he := entry_ok (k:=T-1) (j:=k+1) (by omega) hi hok
    rw [next_at bits height d f k i hi] at he
    have step := next_value bits height d (k+1) g s ls qs (checkedState bits height d f k).1
      i hd hi (state_jet bits height d f k) he x
    dsimp only at step
    simp only [traceNumerator,numAt,Nat.add_sub_cancel,
      next_at bits height d (makeFrame bits g s ls qs) k i hi]
    exact step
  · intro n hn hlt i hi
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    simp only [traceRemainder,traceNumerator,Nat.add_sub_cancel,remAt,stepR,val_add,val_mul]
  · intro i hi
    let lst := (checkedState bits height d f (T-1)).1
    have hl : i<lst.length := by dsimp only [lst]; rwa [checkedState_length]
    have mem : lst.getD i default ∈ lst := by
      rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem ..
    have z := List.all_eq_true.mp hzero _ mem
    have parts : (lst.getD i default).residual.value=0 ∧ (lst.getD i default).residual.bound<2^bits := by
      simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using z
    obtain ⟨z0,zb⟩ := parts
    exact val_zero x (matches_zero (state_residual bits height d g s ls qs (T-1) i hi) z0 zb)

/-- The numerical certificate is sufficient for regular exactness of the
compact operator on every chart satisfying its two denominator conditions. -/
theorem regular_action_of_trace {K F : Type*} [Field K] [Field F] [Algebra K F]
    (reg : Subalgebra K F) (P : ClosedPeriod K F)
    (stable : ∀ a∈reg,P.theta a∈reg) (cx : Function.Commute P.theta P.dx)
    (cy : Function.Commute P.theta P.dy) (ht : (P.t:F)∈reg)
    (bits height d T : ℕ) (g s : List ℤ) (ls qs : List (List ℤ)) (hd : 0<d) (hT : 0<T)
    (baseLen : ls.length=d+1) (compactLen : qs.length=d+T)
    (check : checkTrace bits height d T g s ls qs=true)
    (g0 : val (P.t:F) g≠0) (s0 : val (P.t:F) s≠0)
    (ig : (val (P.t:F) g)⁻¹∈reg) (is' : (val (P.t:F) s)⁻¹∈reg) (φ : F)
    (baseExact : Type4.Hermite.ExactIn reg P (action P ls φ)) :
    Type4.Hermite.ExactIn reg P (action P qs φ) :=
  regular_action_exact reg P stable cx cy ht ls qs baseLen compactLen g s _ _
    (evaluatedData_of_trace bits height d T g s ls qs hd hT check (P.t:F)) g0 s0 ig is' φ baseExact

end P10_A264947.CompactEuler.Packed
