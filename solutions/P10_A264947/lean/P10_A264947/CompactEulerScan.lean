import P10_A264947.CompactEulerChecks

/-! Linear-memory scan of the packed compact Euler certificate. Index k=0
holds the reduction of jet d, which is coefficient row n=1 in the proof. -/
namespace P10_A264947.CompactEuler.Packed

open Checks EulerAction P10_A264947.Kronecker

def checkedState (bits height d : ℕ) (f : Frame) : ℕ → List Entry × Bool
  | 0 => let row := start bits height d f; (row,valid row)
  | k+1 =>
    let last := checkedState bits height d f k
    let row := advance bits height d (k+1) f last.1
    (row,last.2 && valid row)

def checkTrace (bits height d T : ℕ) (g s : List ℤ) (ls qs : List (List ℤ)) : Bool :=
  let f := makeFrame bits g s ls qs
  let last := checkedState bits height d f (T-1)
  agrees bits (image bits (ls.getD d [])) f.lead && last.2 && finalZero bits last.1

theorem checkedState_length (bits height d : ℕ) (f : Frame) (k : ℕ) :
    (checkedState bits height d f k).1.length=d := by
  cases k <;> simp [checkedState,start,advance]

theorem start_at (bits height d : ℕ) (f : Frame) (i : ℕ) (hi : i<d) :
    (checkedState bits height d f 0).1.getD i default = firstEntry bits height d f i := by
  simp [checkedState,start,List.getD_eq_getElem?_getD,List.getElem?_range hi]

theorem next_at (bits height d : ℕ) (f : Frame) (k i : ℕ) (hi : i<d) :
    (checkedState bits height d f (k+1)).1.getD i default =
      nextEntry bits height d (k+1) f (checkedState bits height d f k).1 i := by
  simp [checkedState,advance,List.getD_eq_getElem?_getD,List.getElem?_range hi]

theorem checked_prior (bits height d : ℕ) (f : Frame) (k j : ℕ) (hj : j ≤ k)
    (h : (checkedState bits height d f k).2=true) :
    valid (checkedState bits height d f j).1=true := by
  induction k with
  | zero =>
    have eq : j=0 := by omega
    subst j
    exact h
  | succ k ih =>
    have parts : (checkedState bits height d f k).2=true ∧
        valid (advance bits height d (k+1) f (checkedState bits height d f k).1)=true := by
      simpa only [checkedState,Bool.and_eq_true] using h
    obtain ⟨older,current⟩ := parts
    by_cases e : j=k+1
    · subst j; exact current
    · exact ih (by omega) older

theorem entry_ok {bits height d : ℕ} {f : Frame} {k j i : ℕ} (hj : j ≤ k) (hi : i<d)
    (h : (checkedState bits height d f k).2=true) :
    ((checkedState bits height d f j).1.getD i default).ok=true := by
  have all := checked_prior bits height d f k j hj h
  have hl : i<(checkedState bits height d f j).1.length := by rwa [checkedState_length]
  apply List.all_eq_true.mp all
  rw [List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem ..

theorem leading_check {bits : ℕ} (g s : List ℤ) (ls qs : List (List ℤ)) (d : ℕ)
    (h : agrees bits (image bits (ls.getD d [])) (makeFrame bits g s ls qs).lead=true)
    {A : Type*} [CommRing A] (x : A) :
    val x (ls.getD d []) = val x g * val x s := by
  have eq := agrees_sound (matches_image bits (ls.getD d []))
    (matches_mul (matches_image bits g) (matches_image bits s)) h x
  simpa [val_mul] using eq

end P10_A264947.CompactEuler.Packed
