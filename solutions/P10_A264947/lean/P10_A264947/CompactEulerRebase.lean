import P10_A264947.CompactEulerLocal

/-! An intermediate jet can be transferred to a wider radix. Each change
of radix verifies the numerator, its Euler derivative, and the accumulated
remainder before the next transition. -/
namespace P10_A264947.CompactEuler.Packed
open Checks EulerAction P10_A264947.Kronecker

structure CrossImage where
  value : ℤ
  slope : ℤ
  mass : ℕ
  slopeMass : ℕ

def crossImage (src dst : ℕ) : ℕ → ℕ → ℤ → CrossImage
  | 0, b, x => ⟨x,b*x,x.natAbs,(b*x:ℤ).natAbs⟩
  | k+1, b, x =>
    let halves := splitValue (src*2^k) x
    let l := crossImage src dst k b halves.1
    let r := crossImage src dst k (b+2^k) halves.2
    let shift := dst*2^k
    ⟨l.value+(r.value <<< shift),l.slope+(r.slope <<< shift),l.mass+r.mass,l.slopeMass+r.slopeMass⟩

private theorem eval_append {R : Type*} [CommRing R] (x:R) (p q:List ℤ) :
    val x (p++q)=val x p + x^p.length * val x q := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.cons_append,val_cons,List.length_cons,ih,pow_succ]; ring

private theorem append_mass (p q : List ℤ) : mass (p++q)=mass p+mass q := by
  induction p with
  | nil => simp [mass]
  | cons a p ih => simp [mass,ih,Nat.add_assoc]

private theorem append_weighted (b : ℕ) (p q : List ℤ) :
    weighted b (p++q)=weighted b p ++ weighted (b+p.length) q := by
  simp only [weighted,List.mapIdx_append]
  congr 1
  apply congrArg (fun f : ℕ → ℤ → ℤ => q.mapIdx f)
  funext i c
  rw [show b+(i+p.length)=b+p.length+i by omega]

theorem cross_spec (src dst k b : ℕ) (x : ℤ) :
    let p := digits src k x
    let s := crossImage src dst k b x
    val (2^dst:ℤ) p = s.value ∧ val (2^dst:ℤ) (weighted b p)=s.slope ∧
    mass p=s.mass ∧ mass (weighted b p)=s.slopeMass := by
  induction k generalizing b x with
  | zero => simp [digits,crossImage,weighted,mass,val_cons]
  | succ k ih =>
    let a := splitValue (src*2^k) x
    let p := digits src k a.1
    let q := digits src k a.2
    obtain ⟨l0,l1,l2,l3⟩ := ih b a.1
    obtain ⟨r0,r1,r2,r3⟩ := ih (b+2^k) a.2
    have len : p.length=2^k := digits_length ..
    have wlen : (weighted b p).length=2^k := by simp [weighted,len]
    change val (2^dst:ℤ) (p++q) = _ ∧ val (2^dst:ℤ) (weighted b (p++q)) = _ ∧
      mass (p++q)=_ ∧ mass (weighted b (p++q))=_
    rw [append_weighted,eval_append,eval_append,append_mass,append_mass,len,wlen]
    change val (2^dst:ℤ) p = _ at l0
    change val (2^dst:ℤ) q = _ at r0
    change val (2^dst:ℤ) (weighted b p) = _ at l1
    change val (2^dst:ℤ) (weighted (b+2^k) q) = _ at r1
    change mass p = _ at l2
    change mass q = _ at r2
    change mass (weighted b p) = _ at l3
    change mass (weighted (b+2^k) q) = _ at r3
    rw [l0,r0,l1,r1,l2,r2,l3,r3]
    simp only [crossImage,←pow_mul,Int.shiftLeft_eq]
    dsimp only [a]
    exact ⟨by ring,by ring,rfl,rfl⟩

private def CrossImage.primal (s : CrossImage) : Image := ⟨s.value,s.mass⟩
private def CrossImage.derivative (s : CrossImage) : Image := ⟨s.slope,s.slopeMass⟩

def rebase (oldBits oldHeight bits height : ℕ) (e : Entry) : Entry :=
  let N := crossImage oldBits bits oldHeight 0 e.jet.value.value
  let R := crossImage oldBits bits oldHeight 0 e.residual.value
  let j := decodeJet bits height N.value
  ⟨j,⟨R.value,e.residual.bound⟩,
    agrees bits j.value N.primal && agrees bits j.slope N.derivative &&
      agrees oldBits e.residual ⟨e.residual.value,R.mass⟩⟩

theorem rebase_jet (oldBits oldHeight bits height : ℕ) (e : Entry) :
    JetOK bits height (rebase oldBits oldHeight bits height e) := decodeJet_spec ..

private theorem cross_matches (src dst k : ℕ) (x : ℤ) :
    let s := crossImage src dst k 0 x
    Matches dst (digits src k x) s.primal ∧ Matches dst (ptheta (digits src k x)) s.derivative := by
  obtain ⟨a,b,c,d⟩ := cross_spec src dst k 0 x
  have eq (p : List ℤ) : weighted 0 p=ptheta p := by simp [weighted,ptheta]
  rw [eq] at b d
  exact ⟨⟨a,c.le⟩,⟨b,d.le⟩⟩

theorem rebase_num_value (oldBits oldHeight bits height : ℕ) (e : Entry)
    (h : (rebase oldBits oldHeight bits height e).ok = true) {A : Type*} [CommRing A] (x : A) :
    val x (num bits height (rebase oldBits oldHeight bits height e)) = val x (num oldBits oldHeight e) := by
  simp only [rebase,Bool.and_eq_true] at h
  exact agrees_sound (rebase_jet ..).1 (cross_matches oldBits bits oldHeight e.jet.value.value).1 h.1.1 x

theorem rebase_slope_value (oldBits oldHeight bits height : ℕ) (e : Entry)
    (h : (rebase oldBits oldHeight bits height e).ok = true) {A : Type*} [CommRing A] (x : A) :
    val x (ptheta (num bits height (rebase oldBits oldHeight bits height e))) =
      val x (ptheta (num oldBits oldHeight e)) := by
  simp only [rebase,Bool.and_eq_true] at h
  exact agrees_sound (rebase_jet ..).2 (cross_matches oldBits bits oldHeight e.jet.value.value).2 h.1.2 x

theorem rebase_residual (oldBits oldHeight bits height : ℕ) (e : Entry) (p : List ℤ)
    (hm : Matches oldBits p e.residual) (h : (rebase oldBits oldHeight bits height e).ok=true) :
    Matches bits p (rebase oldBits oldHeight bits height e).residual := by
  simp only [rebase,Bool.and_eq_true] at h
  let s := crossImage oldBits bits oldHeight 0 e.residual.value
  have rep := stats_spec oldBits oldHeight 0 e.residual.value
  have cross := cross_spec oldBits bits oldHeight 0 e.residual.value
  have old : Matches oldBits (digits oldBits oldHeight e.residual.value) ⟨e.residual.value,s.mass⟩ :=
    ⟨rep.1,cross.2.2.1.le⟩
  exact ⟨(agrees_sound hm old h.2 (2^bits:ℤ)).trans cross.1,hm.2⟩

end P10_A264947.CompactEuler.Packed
