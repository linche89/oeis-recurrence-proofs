import P10_A264947.Kronecker

/-! Signed radix splitting for the Euler-jet check. A node covers a known
power-of-two number of coefficients. Along with the packed value we compute
the packed Euler derivative and bounds on both coefficient masses. -/
namespace P10_A264947.CompactEuler.Packed
open Checks EulerAction P10_A264947.Kronecker

def weighted (b : ℕ) (p : List ℤ) : List ℤ := p.mapIdx (fun j c => ((b+j:ℕ):ℤ)*c)

private theorem val_append {R : Type*} [CommRing R] (x:R) (p q:List ℤ) :
    val x (p++q)=val x p + x^p.length * val x q := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.cons_append,val_cons,List.length_cons,ih,pow_succ]; ring

private theorem mass_append (p q : List ℤ) : mass (p++q)=mass p+mass q := by
  induction p with
  | nil => simp [mass]
  | cons a p ih => simp [mass,ih,Nat.add_assoc]

private theorem weighted_append (b : ℕ) (p q : List ℤ) :
    weighted b (p++q)=weighted b p ++ weighted (b+p.length) q := by
  simp only [weighted,List.mapIdx_append]
  congr 1
  apply congrArg (fun f : ℕ → ℤ → ℤ => q.mapIdx f)
  funext i c
  rw [show b+(i+p.length)=b+p.length+i by omega]

def splitValue (shift : ℕ) (x : ℤ) : ℤ × ℤ :=
  if x=0 then (0,0) else
    let upper := (x+(1 <<< (shift-1))) >>> shift
    (x-(upper <<< shift),upper)

def digits (bits : ℕ) : ℕ → ℤ → List ℤ
  | 0, x => [x]
  | k+1, x =>
    let halves := splitValue (bits*2^k) x
    digits bits k halves.1 ++ digits bits k halves.2

theorem digits_length (bits k : ℕ) (x : ℤ) : (digits bits k x).length=2^k := by
  induction k generalizing x with
  | zero => simp [digits]
  | succ k ih => simp [digits,ih,pow_succ,Nat.mul_two]

structure Stats where
  slope : ℤ
  mass : ℕ
  slopeMass : ℕ
deriving Inhabited

def stats (bits : ℕ) : ℕ → ℕ → ℤ → Stats
  | 0, b, x => ⟨b*x,x.natAbs,(b*x:ℤ).natAbs⟩
  | k+1, b, x =>
    let shift := bits*2^k
    let halves := splitValue shift x
    let l := stats bits k b halves.1
    let r := stats bits k (b+2^k) halves.2
    ⟨l.slope + (r.slope <<< shift),l.mass+r.mass,l.slopeMass+r.slopeMass⟩

theorem stats_spec (bits k b : ℕ) (x : ℤ) :
    val (2^bits:ℤ) (digits bits k x)=x ∧
    val (2^bits:ℤ) (weighted b (digits bits k x))=(stats bits k b x).slope ∧
    mass (digits bits k x)=(stats bits k b x).mass ∧
    mass (weighted b (digits bits k x))=(stats bits k b x).slopeMass := by
  induction k generalizing b x with
  | zero => simp [digits,weighted,stats,mass,val_cons]
  | succ k ih =>
    let halves := splitValue (bits*2^k) x
    obtain ⟨l0,l1,l2,l3⟩ := ih b halves.1
    obtain ⟨r0,r1,r2,r3⟩ := ih (b+2^k) halves.2
    have eh : halves.1+(halves.2 <<< (bits*2^k))=x := by
      by_cases h : x=0 <;> simp [halves,splitValue,h]
    let p := digits bits k halves.1
    let q := digits bits k halves.2
    have len : p.length=2^k := digits_length .. 
    have wlen : (weighted b p).length=2^k := by simp [weighted,len]
    change val (2^bits:ℤ) (p++q)=x ∧ val (2^bits:ℤ) (weighted b (p++q)) =
      (stats bits k b halves.1).slope + ((stats bits k (b+2^k) halves.2).slope <<< (bits*2^k)) ∧
      mass (p++q) = _ ∧ mass (weighted b (p++q)) = _
    rw [weighted_append,val_append,val_append,mass_append,mass_append,len,wlen]
    change val (2^bits:ℤ) p = halves.1 at l0
    change val (2^bits:ℤ) q = halves.2 at r0
    change val (2^bits:ℤ) (weighted b p) = _ at l1
    change val (2^bits:ℤ) (weighted (b+2^k) q) = _ at r1
    change mass p = _ at l2
    change mass q = _ at r2
    change mass (weighted b p) = _ at l3
    change mass (weighted (b+2^k) q) = _ at r3
    rw [l0,r0,l1,r1,l2,r2,l3,r3]
    simp only [←pow_mul,Int.shiftLeft_eq] at eh ⊢
    exact ⟨by linear_combination eh,by ring,rfl,rfl⟩

end P10_A264947.CompactEuler.Packed
