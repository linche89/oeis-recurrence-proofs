import P10_A264947.CompactEulerChecks

/-! Factoring out the common packed integer G removes a wide multiplication
from each normalized jet column. The result agrees with the reference check
on arbitrary inputs, including frames that do not have the required factor. -/
namespace P10_A264947.CompactEuler.Packed
open P10_A264947.Kronecker

private def reducedEntry (bits height d n : ℕ) (f : Frame) (old : List Entry) (ds : ℤ) (i : ℕ) : Entry :=
  let a := old.getD i default
  let last := (old.getD (d-1) default).jet.value
  let prior := if i=0 then zeroI else (old.getD (i-1) default).jet.value
  let li := f.L.getD i zeroI
  let common := f.S.value*(a.jet.slope.value+prior.value) - n*ds*a.jet.value.value
  let tail := f.sdG.value*a.jet.value.value+li.value*last.value
  let j := decodeJet bits height (common + (-tail)/f.G.value)
  let r := addI (mulI f.S a.residual) (mulI (f.Q.getD (d+n) zeroI) j.value)
  let rhsSize := f.lead.bound*(a.jet.slope.bound+prior.bound) +
    (f.sdG.bound+n*f.gdS.bound)*a.jet.value.bound + li.bound*last.bound
  ⟨j,r,(f.G.value*(common-j.value.value) == tail) &&
    f.G.bound*j.value.bound+rhsSize < 2^bits⟩

private theorem reduced_eq (bits height d n : ℕ) (f : Frame) (old : List Entry) (ds : ℤ) (i : ℕ)
    (hn : f.G.value≠0) (hl : f.lead.value=f.G.value*f.S.value)
    (hd : f.gdS.value=f.G.value*ds) :
    nextEntry bits height d n f old i = reducedEntry bits height d n f old ds i := by
  let a := old.getD i default
  let top := (old.getD (d-1) default).jet.value
  let prior := if i=0 then zeroI else (old.getD (i-1) default).jet.value
  let li := f.L.getD i zeroI
  let A := f.S.value*(a.jet.slope.value+prior.value) - n*ds*a.jet.value.value
  let B := f.sdG.value*a.jet.value.value+li.value*top.value
  let rhs := subI (subI (mulI f.lead (addI a.jet.slope prior))
    (mulI (addI f.sdG (scaleI n f.gdS)) a.jet.value)) (mulI li top)
  have identity : rhs.value = A*f.G.value+(-B) := by
    simp only [rhs,subI,mulI,addI,scaleI,A,B,hl,hd]
    ring
  have div : rhs.value/f.G.value=A+(-B)/f.G.value := by
    rw [identity,Int.mul_add_ediv_right _ _ hn]
  let j := decodeJet bits height (A+(-B)/f.G.value)
  have flags : (f.G.value*j.value.value == rhs.value) = (f.G.value*(A-j.value.value) == B) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,identity]
    constructor <;> intro e <;> linear_combination -e
  let out (jet:Jet) := addI (mulI f.S a.residual) (mulI (f.Q.getD (d+n) zeroI) jet.value)
  let size := f.lead.bound*(a.jet.slope.bound+prior.bound) +
    (f.sdG.bound+n*f.gdS.bound)*a.jet.value.bound + li.bound*top.bound
  have sizeEq : rhs.bound=size := by simp [rhs,size,subI,addI,mulI,scaleI]
  change (⟨decodeJet bits height (rhs.value/f.G.value),
      out (decodeJet bits height (rhs.value/f.G.value)),
      agrees bits (mulI f.G (decodeJet bits height (rhs.value/f.G.value)).value) rhs⟩ : Entry) =
    ⟨j,out j,(f.G.value*(A-j.value.value) == B) && f.G.bound*j.value.bound+size < 2^bits⟩
  rw [div]
  change (⟨j,out j,agrees bits (mulI f.G j.value) rhs⟩ : Entry) = _
  apply congrArg (fun ok : Bool => (⟨j,out j,ok⟩ : Entry))
  simp only [agrees,mulI,flags,sizeEq]


def advanceFast (bits height d n : ℕ) (f : Frame) (old : List Entry) : List Entry :=
  let ds := f.gdS.value / f.G.value
  if f.G.value≠0 ∧ f.lead.value=f.G.value*f.S.value ∧ f.gdS.value=f.G.value*ds then
    (List.range d).map (reducedEntry bits height d n f old ds)
  else (List.range d).map (nextEntry bits height d n f old)

@[csimp] theorem advance_fast : @advance = @advanceFast := by
  funext bits height d n f old
  let ds := f.gdS.value / f.G.value
  change (List.range d).map (nextEntry bits height d n f old) =
    if f.G.value≠0 ∧ f.lead.value=f.G.value*f.S.value ∧ f.gdS.value=f.G.value*ds then
      (List.range d).map (reducedEntry bits height d n f old ds)
    else (List.range d).map (nextEntry bits height d n f old)
  split
  · rename_i h
    exact List.map_congr_left (fun i _ => reduced_eq _ _ _ _ _ _ _ _ h.1 h.2.1 h.2.2)
  · rfl

end P10_A264947.CompactEuler.Packed
