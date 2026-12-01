import P10_A264947.EulerAction
import Mathlib.Data.Int.Bitwise

/-! Deterministic single-point polynomial verification by a coefficient bound.
The ascending-coefficient list can be symbolic: only its evaluation and a
bound on the sum of the absolute coefficients need to be computed. -/
namespace P10_A264947.Kronecker
open Checks EulerAction

def mass : List ℤ → ℕ
  | [] => 0
  | a::p => a.natAbs+mass p

theorem mass_add (p q : List ℤ) : mass (padd p q) ≤ mass p+mass q := by
  induction p generalizing q with
  | nil => simp [padd,mass]
  | cons a p ih =>
    cases q with
    | nil => simp [padd,mass]
    | cons b q =>
      simp only [padd,mass]
      have h := Int.natAbs_add_le a b
      have e := ih q
      omega

theorem mass_scale (c : ℤ) (p : List ℤ) : mass (pscale c p)= c.natAbs*mass p := by
  induction p with
  | nil => simp [pscale,mass]
  | cons a p ih =>
    change (c*a).natAbs+mass (pscale c p) = c.natAbs*(a.natAbs+mass p)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

theorem mass_mul (p q : List ℤ) : mass (pmul p q) ≤ mass p*mass q := by
  induction p with
  | nil => simp [pmul,mass]
  | cons a p ih =>
    have h := mass_add (pscale a q) (0::pmul p q)
    simp only [mass_scale,mass,Int.natAbs_zero,Nat.zero_add] at h
    simpa only [pmul,mass,Nat.add_mul] using
      h.trans (Nat.add_le_add_left ih _)

theorem mass_sub (p q : List ℤ) : mass (psub p q) ≤ mass p+mass q := by
  simpa only [psub,mass_scale,Int.natAbs_neg,Int.natAbs_one,Nat.one_mul] using mass_add p (pscale (-1) q)

/-- If the integer base exceeds every absolute coefficient, zero at this
single base certifies the zero polynomial. -/
theorem zero_of_mass (p : List ℤ) (base : ℕ) (h : mass p < base) (he : val (base:ℤ) p=0) :
    pIsZero p = true := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change a.natAbs+mass p < base at h
    rw [val_cons,Int.cast_id] at he
    have dvd : (base:ℤ) ∣ a := ⟨-val (base:ℤ) p, by linear_combination he⟩
    have ha := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by simpa using (show a.natAbs<base by omega))
    have bn : (base:ℤ)≠0 := by exact_mod_cast (show base≠0 by omega)
    rw [ha,zero_add] at he
    have hp := ih (by omega) ((mul_eq_zero.mp he).resolve_left bn)
    simpa [pIsZero,ha] using hp

/-- Multiplication by the chosen power of two uses a single integer shift. -/
def pack (bits : ℕ) : List ℤ → ℤ
  | [] => 0
  | c::cs => c+(pack bits cs <<< bits)

theorem pack_eq (bits : ℕ) (p : List ℤ) : pack bits p=val (2^bits:ℤ) p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [pack,Int.shiftLeft_eq,ih,val_cons,Int.cast_id]
    ring

structure Image where
  value : ℤ
  bound : ℕ
deriving Inhabited

def image (bits : ℕ) (p : List ℤ) : Image := ⟨pack bits p,mass p⟩

def Matches (bits : ℕ) (p : List ℤ) (s : Image) : Prop :=
  val (2^bits:ℤ) p=s.value ∧ mass p≤s.bound

theorem matches_image (bits : ℕ) (p : List ℤ) : Matches bits p (image bits p) :=
  ⟨(pack_eq _ _).symm,le_rfl⟩

def subProducts (a b c d : List ℤ) := psub (pmul a b) (pmul c d)

def subImages (a b c d : Image) : Image :=
  ⟨a.value*b.value-c.value*d.value,a.bound*b.bound+c.bound*d.bound⟩

theorem matches_sub {bits : ℕ} {a b c d : List ℤ} {A B C D : Image}
    (ha : Matches bits a A) (hb : Matches bits b B) (hc : Matches bits c C) (hd : Matches bits d D) :
    Matches bits (subProducts a b c d) (subImages A B C D) := by
  constructor
  · simp only [subProducts,psub,val_add,val_scale,val_mul,ha.1,hb.1,hc.1,hd.1,subImages]
    push_cast
    ring
  · exact (mass_sub _ _).trans (Nat.add_le_add ((mass_mul _ _).trans (Nat.mul_le_mul ha.2 hb.2))
      ((mass_mul _ _).trans (Nat.mul_le_mul hc.2 hd.2)))

theorem matches_zero {bits : ℕ} {p : List ℤ} {s : Image} (hm : Matches bits p s)
    (hz : s.value=0) (hb : s.bound<2^bits) : pIsZero p=true := by
  apply zero_of_mass p (2^bits) (hm.2.trans_lt hb)
  push_cast
  exact hm.1.trans hz

end P10_A264947.Kronecker
