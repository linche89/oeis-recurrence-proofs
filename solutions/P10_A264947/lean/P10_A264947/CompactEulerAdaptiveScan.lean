import P10_A264947.CompactEulerRebase
import P10_A264947.CompactEulerFast

namespace P10_A264947.CompactEuler.Packed.Adaptive
open EulerAction Checks P10_A264947.Kronecker

/-- Width is indexed by the mathematical jet number n, starting at one.
Within a constant-width segment the packed operator frame is reused. -/
structure Input where
  width : ℕ → ℕ
  height : ℕ
  d : ℕ
  g : List ℤ
  s : List ℤ
  ls : List (List ℤ)
  qs : List (List ℤ)

structure Snapshot where
  row : List Entry
  frame : Frame
  ok : Bool

def Input.bits (C : Input) (k : ℕ) := C.width (k+1)
def Input.frame (C : Input) (k : ℕ) := makeFrame (C.bits k) C.g C.s C.ls C.qs

def Input.transfer (C : Input) (k : ℕ) (old : List Entry) : List Entry :=
  if C.bits k=C.bits (k+1) then old else old.map (rebase (C.bits k) C.height (C.bits (k+1)) C.height)

def Input.nextFrame (C : Input) (k : ℕ) (f : Frame) : Frame :=
  if C.bits k=C.bits (k+1) then f else C.frame (k+1)

def Input.state (C : Input) : ℕ → Snapshot
  | 0 =>
    let f := C.frame 0
    let row := start (C.bits 0) C.height C.d f
    ⟨row,f,valid row⟩
  | k+1 =>
    let prev := C.state k
    let carry := C.transfer k prev.row
    let f := C.nextFrame k prev.frame
    let row := advance (C.bits (k+1)) C.height C.d (k+1) f carry
    ⟨row,f, prev.ok && valid carry && valid row⟩

def Input.carried (C : Input) (k : ℕ) := C.transfer k (C.state k).row

def Input.check (C : Input) (T : ℕ) : Bool :=
  let last := C.state (T-1)
  agrees (C.bits 0) (image (C.bits 0) (C.ls.getD C.d [])) (C.frame 0).lead &&
    last.ok && finalZero (C.bits (T-1)) last.row

def checkTrace (width : ℕ → ℕ) (height d T : ℕ) (g s : List ℤ) (ls qs : List (List ℤ)) : Bool :=
  (Input.mk width height d g s ls qs).check T

theorem Input.state_frame (C : Input) (k : ℕ) : (C.state k).frame=C.frame k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change C.nextFrame k (C.state k).frame=C.frame (k+1)
    rw [ih,Input.nextFrame]
    split_ifs with h
    · simp only [Input.frame,h]
    · rfl

theorem Input.state_next_row (C : Input) (k : ℕ) : (C.state (k+1)).row =
    advance (C.bits (k+1)) C.height C.d (k+1) (C.frame (k+1)) (C.carried k) := by
  change advance _ _ _ _ (C.state (k+1)).frame _=_
  rw [C.state_frame]
  rfl

theorem Input.state_length (C : Input) (k : ℕ) : (C.state k).row.length=C.d := by
  cases k with
  | zero => simp [Input.state,start]
  | succ k => simp [C.state_next_row,advance]

theorem Input.carry_length (C : Input) (k : ℕ) : (C.carried k).length=C.d := by
  unfold Input.carried Input.transfer
  split_ifs <;> simp [C.state_length]

theorem Input.step_ok (C : Input) {k : ℕ} (ok : (C.state (k+1)).ok=true) :
    (C.state k).ok=true ∧ valid (C.carried k)=true ∧ valid (C.state (k+1)).row=true := by
  change ((C.state k).ok && valid (C.carried k) && valid (C.state (k+1)).row)=true at ok
  simp only [Bool.and_eq_true] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

theorem Input.prior_ok (C : Input) {k j : ℕ} (bound : j ≤ k) (ok : (C.state k).ok=true) :
    (C.state j).ok=true := by
  induction k with
  | zero =>
    have h : j=0 := by omega
    simpa [h] using ok
  | succ k ih =>
    by_cases h : j=k+1
    · simpa [h] using ok
    · exact ih (by omega) (C.step_ok ok).1

theorem Input.current_valid (C : Input) {k : ℕ} (h : (C.state k).ok=true) : valid (C.state k).row=true := by
  cases k with
  | zero => exact h
  | succ k => exact (C.step_ok h).2.2

def Input.entry (C : Input) (k i : ℕ) := (C.state k).row.getD i default
def Input.carry (C : Input) (k i : ℕ) := (C.carried k).getD i default

theorem Input.entry_init (C : Input) (i : ℕ) (hi : i<C.d) :
    C.entry 0 i=firstEntry (C.bits 0) C.height C.d (C.frame 0) i := by
  simp [Input.entry,Input.state,start,List.getD_eq_getElem?_getD,List.getElem?_range hi]

theorem Input.entry_next (C : Input) (k i : ℕ) (hi : i<C.d) :
    C.entry (k+1) i=nextEntry (C.bits (k+1)) C.height C.d (k+1) (C.frame (k+1)) (C.carried k) i := by
  simp [Input.entry,C.state_next_row,advance,List.getD_eq_getElem?_getD,List.getElem?_range hi]

theorem Input.carry_eq (C : Input) (k i : ℕ) (hi : i<C.d) :
    C.carry k i = if C.bits k=C.bits (k+1) then C.entry k i else
      rebase (C.bits k) C.height (C.bits (k+1)) C.height (C.entry k i) := by
  unfold Input.carry Input.carried Input.transfer Input.entry
  split_ifs
  · rfl
  · have h0 : i<(C.state k).row.length := by rwa [C.state_length]
    rw [List.getD_eq_getElem _ _ (by simpa using h0),List.getD_eq_getElem _ _ h0]
    simp

private theorem valid_get {s : List Entry} (h : valid s=true) (i : ℕ) (hi : i<s.length) :
    (s.getD i default).ok=true := by
  apply List.all_eq_true.mp h
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem ..

theorem Input.entry_ok (C : Input) {k i : ℕ} (hi : i<C.d) (h : (C.state k).ok=true) :
    (C.entry k i).ok=true := valid_get (C.current_valid h) _ (by rwa [C.state_length])

theorem Input.carry_ok (C : Input) {k i : ℕ} (hi : i<C.d) (h : (C.state (k+1)).ok=true) :
    (C.carry k i).ok=true := valid_get (C.step_ok h).2.1 _ (by rwa [C.carry_length])

end P10_A264947.CompactEuler.Packed.Adaptive
