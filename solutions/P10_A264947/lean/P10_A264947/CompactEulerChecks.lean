import P10_A264947.CompactEulerPacked

namespace P10_A264947.CompactEuler.Packed
open Checks EulerAction P10_A264947.Kronecker

def addI (a b : Image) : Image := ⟨a.value+b.value,a.bound+b.bound⟩
def subI (a b : Image) : Image := ⟨a.value-b.value,a.bound+b.bound⟩
def mulI (a b : Image) : Image := ⟨a.value*b.value,a.bound*b.bound⟩
def scaleI (k : ℤ) (a : Image) : Image := ⟨k*a.value,k.natAbs*a.bound⟩

theorem matches_add {bits : ℕ} {p q : List ℤ} {a b : Image}
    (hp : Matches bits p a) (hq : Matches bits q b) : Matches bits (padd p q) (addI a b) :=
  ⟨by simp [addI,hp.1,hq.1,val_add],(mass_add p q).trans (Nat.add_le_add hp.2 hq.2)⟩

theorem matches_negadd {bits : ℕ} {p q : List ℤ} {a b : Image}
    (hp : Matches bits p a) (hq : Matches bits q b) : Matches bits (psub p q) (subI a b) :=
  ⟨by simp [subI,psub,val_add,val_scale,hp.1,hq.1]; ring,
    (mass_sub p q).trans (Nat.add_le_add hp.2 hq.2)⟩

theorem matches_mul {bits : ℕ} {p q : List ℤ} {a b : Image}
    (hp : Matches bits p a) (hq : Matches bits q b) : Matches bits (pmul p q) (mulI a b) :=
  ⟨by simp [mulI,val_mul,hp.1,hq.1],(mass_mul p q).trans (Nat.mul_le_mul hp.2 hq.2)⟩

theorem matches_scale {bits : ℕ} {p : List ℤ} {a : Image} (k : ℤ)
    (hp : Matches bits p a) : Matches bits (pscale k p) (scaleI k a) :=
  ⟨by simp [scaleI,val_scale,hp.1],by rw [mass_scale];exact Nat.mul_le_mul_left _ hp.2⟩

def agrees (bits : ℕ) (a b : Image) : Bool :=
  a.value == b.value && a.bound+b.bound < 2^bits

theorem agrees_sound {bits : ℕ} {p q : List ℤ} {a b : Image}
    (hp : Matches bits p a) (hq : Matches bits q b) (h : agrees bits a b=true)
    {F : Type*} [CommRing F] (x : F) : val x p = val x q := by
  obtain ⟨hv,hb⟩ := (show a.value=b.value ∧ a.bound+b.bound<2^bits by
    simpa [agrees] using h)
  have hz := matches_zero (matches_negadd hp hq) (by simp [subI,hv]) hb
  have v := val_zero x hz
  simp only [psub,val_add,val_scale,Int.cast_neg,Int.cast_one,neg_one_mul] at v
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using v)

structure Jet where
  value : Image
  slope : Image
deriving Inhabited

def decodeJet (bits height : ℕ) (x : ℤ) : Jet :=
  let s := stats bits height 0 x
  ⟨⟨x,s.mass⟩,⟨s.slope,s.slopeMass⟩⟩

theorem decodeJet_spec (bits height : ℕ) (x : ℤ) :
    Matches bits (digits bits height x) (decodeJet bits height x).value ∧
    Matches bits (ptheta (digits bits height x)) (decodeJet bits height x).slope := by
  obtain ⟨a,b,c,d⟩ := stats_spec bits height 0 x
  have eq (p : List ℤ) : weighted 0 p=ptheta p := by simp [weighted,ptheta]
  rw [eq] at b d
  exact ⟨⟨a,c.le⟩,⟨b,d.le⟩⟩

structure Frame where
  G : Image
  S : Image
  lead : Image
  sdG : Image
  gdS : Image
  L : List Image
  Q : List Image
deriving Inhabited

def makeFrame (bits : ℕ) (g s : List ℤ) (l q : List (List ℤ)) : Frame :=
  let G := image bits g
  let S := image bits s
  ⟨G,S,mulI G S,mulI S (image bits (ptheta g)),mulI G (image bits (ptheta s)),
    l.map (image bits),q.map (image bits)⟩

structure Entry where
  jet : Jet
  residual : Image
  ok : Bool
deriving Inhabited

def zeroI : Image := ⟨0,0⟩

def firstEntry (bits height d : ℕ) (f : Frame) (i : ℕ) : Entry :=
    let target := scaleI (-1) (f.L.getD i zeroI)
    let j := decodeJet bits height target.value
    let r := addI (mulI f.lead (f.Q.getD i zeroI)) (mulI (f.Q.getD d zeroI) j.value)
    ⟨j,r,agrees bits j.value target⟩

def start (bits height d : ℕ) (f : Frame) := (List.range d).map (firstEntry bits height d f)

/-- The candidate quotient is computed as a signed packed integer.
Its decoded polynomial is certified by cross multiplication and the mass
bound before it is used at the next step. -/
def nextEntry (bits height d n : ℕ) (f : Frame) (old : List Entry) (i : ℕ) : Entry :=
  let factor := addI f.sdG (scaleI n f.gdS)
  let top := (old.getD (d-1) default).jet.value
  let prior := if i=0 then zeroI else (old.getD (i-1) default).jet.value
  let a := old.getD i default
  let rhs := subI (subI (mulI f.lead (addI a.jet.slope prior)) (mulI factor a.jet.value))
    (mulI (f.L.getD i zeroI) top)
  let j := decodeJet bits height (rhs.value / f.G.value)
  let r := addI (mulI f.S a.residual) (mulI (f.Q.getD (d+n) zeroI) j.value)
  ⟨j,r,agrees bits (mulI f.G j.value) rhs⟩

def advance (bits height d n : ℕ) (f : Frame) (old : List Entry) :=
  (List.range d).map (nextEntry bits height d n f old)

def valid (s : List Entry) := s.all (fun a => a.ok)
def finalZero (bits : ℕ) (s : List Entry) :=
  s.all (fun a => a.residual.value == 0 && a.residual.bound < 2^bits)

end P10_A264947.CompactEuler.Packed
