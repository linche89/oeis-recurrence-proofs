import P10_A264947.CompactEulerChecks

namespace P10_A264947.CompactEuler.Packed
open Checks EulerAction P10_A264947.Kronecker

def num (bits height : ℕ) (e : Entry) := digits bits height e.jet.value.value

def JetOK (bits height : ℕ) (e : Entry) : Prop :=
  Matches bits (num bits height e) e.jet.value ∧ Matches bits (ptheta (num bits height e)) e.jet.slope

def lrow (rows : List (List ℤ)) (i : ℕ) := rows.getD i []
def initR (g s : List ℤ) (qs : List (List ℤ)) (d i : ℕ) (N : List ℤ) :=
  padd (pmul (pmul g s) (lrow qs i)) (pmul (lrow qs d) N)
def stepR (s : List ℤ) (qs : List (List ℤ)) (d n : ℕ) (oldR N : List ℤ) :=
  padd (pmul s oldR) (pmul (lrow qs (d+n)) N)

theorem first_jet (bits height d : ℕ) (f : Frame) (i : ℕ) :
    JetOK bits height (firstEntry bits height d f i) := decodeJet_spec .. 

theorem next_jet (bits height d n : ℕ) (f : Frame) (old : List Entry) (i : ℕ) :
    JetOK bits height (nextEntry bits height d n f old i) := decodeJet_spec ..

private theorem row_matches (bits : ℕ) (p : List (List ℤ)) (i : ℕ) :
    Matches bits (lrow p i) ((p.map (image bits)).getD i zeroI) := by
  induction p generalizing i with
  | nil => simp [Matches,lrow,zeroI,Kronecker.mass,val_nil]
  | cons p ps ih =>
    cases i with
    | zero => exact matches_image bits p
    | succ i => exact ih i

theorem first_residual (bits height d : ℕ) (g s : List ℤ) (ls qs : List (List ℤ)) (i : ℕ) :
    let e := firstEntry bits height d (makeFrame bits g s ls qs) i
    Matches bits (initR g s qs d i (num bits height e)) e.residual := by
  dsimp only
  exact matches_add (matches_mul (matches_mul (matches_image ..) (matches_image ..)) (row_matches ..))
    (matches_mul (row_matches ..) (first_jet ..).1)

theorem first_value (bits height d : ℕ) (g s : List ℤ) (ls qs : List (List ℤ)) (i : ℕ)
    (h : (firstEntry bits height d (makeFrame bits g s ls qs) i).ok=true)
    {A : Type*} [CommRing A] (x : A) :
    val x (num bits height (firstEntry bits height d (makeFrame bits g s ls qs) i)) = - val x (lrow ls i) := by
  have eqn := agrees_sound (first_jet bits height d (makeFrame bits g s ls qs) i).1
    (matches_scale (-1) (row_matches bits ls i)) h x
  simpa only [val_scale,Int.cast_neg,Int.cast_one,neg_one_mul] using eqn

theorem next_residual (bits height d n : ℕ) (g s : List ℤ) (ls qs : List (List ℤ))
    (old : List Entry) (i : ℕ) (oldR : List ℤ)
    (hm : Matches bits oldR (old.getD i default).residual) :
    let e := nextEntry bits height d n (makeFrame bits g s ls qs) old i
    Matches bits (stepR s qs d n oldR (num bits height e)) e.residual := by
  dsimp only
  exact matches_add (matches_mul (matches_image ..) hm) (matches_mul (row_matches ..) (next_jet ..).1)

theorem next_value (bits height d n : ℕ) (g s : List ℤ) (ls qs : List (List ℤ))
    (old : List Entry) (i : ℕ) (hd : 0<d) (hi : i<d)
    (jets : ∀ k<d, JetOK bits height (old.getD k default))
    (h : (nextEntry bits height d n (makeFrame bits g s ls qs) old i).ok=true)
    {A : Type*} [CommRing A] (x : A) :
    let N := fun k => num bits height (old.getD k default)
    let e := nextEntry bits height d n (makeFrame bits g s ls qs) old i
    val x g * val x (num bits height e) =
      val x g*val x s*(val x (ptheta (N i))+(if i=0 then 0 else val x (N (i-1)))) -
        (val x s*val x (ptheta g)+(n:A)*val x g*val x (ptheta s))*val x (N i) -
        val x (lrow ls i)*val x (N (d-1)) := by
  let f := makeFrame bits g s ls qs
  let N := fun k => num bits height (old.getD k default)
  have prev : Matches bits (if i=0 then [] else N (i-1))
      (if i=0 then zeroI else (old.getD (i-1) default).jet.value) := by
    split_ifs with hz
    · exact ⟨rfl,le_rfl⟩
    · exact (jets _ (by omega)).1
  have hg := matches_image bits g
  have hs := matches_image bits s
  have factor := matches_add (matches_mul hs (matches_image bits (ptheta g)))
    (matches_scale (n:ℤ) (matches_mul hg (matches_image bits (ptheta s))))
  have rhs := matches_negadd (matches_negadd
    (matches_mul (matches_mul hg hs) (matches_add (jets i hi).2 prev))
    (matches_mul factor (jets i hi).1)) (matches_mul (row_matches bits ls i) (jets (d-1) (by omega)).1)
  have eqn := agrees_sound (matches_mul hg (next_jet bits height d n f old i).1) rhs h x
  dsimp only
  simp only [psub,val_add,val_scale,val_mul,Int.cast_neg,Int.cast_one,neg_one_mul,Int.cast_natCast] at eqn
  split_ifs at eqn ⊢ <;> (try simp only [val_nil] at eqn) <;> linear_combination eqn

end P10_A264947.CompactEuler.Packed
