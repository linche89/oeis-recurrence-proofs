import P10_A264947.Checks
import Mathlib

namespace P10_A264947.Exclusion

open Finset Matrix

abbrev prime : ℕ := 65521
abbrev K := ZMod prime
instance : Fact (Nat.Prime prime) := ⟨by norm_num [prime]⟩

/-- A dense table with bounds carried in its type. The checker works on
natural representatives and reduces every entry of each Schur complement. -/
abbrev Table (N : ℕ) := Vector (Vector ℕ N) N

def asMatrix {N : ℕ} (A : Table N) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j => (A[i.val][j.val] : K)

private def cross (a b c d : ℕ) := ((a*b % prime + prime) - c*d % prime) % prime

private lemma cross_cast (a b c d : ℕ) : (cross a b c d : K) = a*b-c*d := by
  have h : c*d % prime ≤ a*b % prime + prime := by
    have := Nat.mod_lt (c*d) (show 0 < prime by decide)
    omega
  simp only [cross, ZMod.natCast_mod, Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self,
    Nat.cast_mul, add_zero]

private def schur {N : ℕ} (A : Table (N+1)) : Table N :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    cross A[0][0] A[i.val+1][j.val+1] A[i.val+1][0] A[0][j.val+1]

private lemma schur_spec {N : ℕ} (A : Table (N+1)) (i j : Fin N) :
    asMatrix (schur A) i j =
      asMatrix A 0 0 * asMatrix A i.succ j.succ - asMatrix A i.succ 0 * asMatrix A 0 j.succ := by
  simpa [asMatrix,schur] using cross_cast A[0][0] A[i.val+1][j.val+1] A[i.val+1][0] A[0][j.val+1]

/-- Certify nonsingularity with a nonzero first pivot at every stage. -/
def check : (N : ℕ) → Table N → Bool
  | 0, _ => true
  | n+1, A => A[0][0] % prime != 0 && check n (schur A)

private theorem zero_kernel (N : ℕ) (A : Table N) (ha : check N A=true) (v : Fin N → K)
    (hv : ∀ i, ∑ j, asMatrix A i j * v j = 0) : v=0 := by
  induction N with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    have h := Bool.and_eq_true_iff.mp ha
    have hp : asMatrix A 0 0 ≠ 0 := by
      have hn : A[0][0] % prime ≠ 0 := by simpa using h.1
      change (A[0][0] : K) ≠ 0
      simpa [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] using hn
    have h0 := hv 0
    rw [Fin.sum_univ_succ] at h0
    have ht : (fun i : Fin n => v i.succ) = 0 := by
      apply ih (schur A) h.2
      intro i
      have hi := hv i.succ
      rw [Fin.sum_univ_succ] at hi
      simp only [schur_spec, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
      linear_combination asMatrix A 0 0 * hi - asMatrix A i.succ 0 * h0
    have ht' (i : Fin n) : v i.succ = 0 := congrFun ht i
    simp only [ht', mul_zero, sum_const_zero, add_zero] at h0
    funext i
    exact Fin.cases ((mul_eq_zero.mp h0).resolve_left hp) ht' i

theorem check_det {N : ℕ} (A : Table N) (h : check N A=true) : (asMatrix A).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w he
  apply sub_eq_zero.mp
  apply zero_kernel N A h
  have hz : (asMatrix A).mulVec (v-w) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
  exact congrFun hz

/-- The column index j*(d+1)+k represents the shift j and power k. -/
def sampleTable (r d : ℕ) : Table ((r+1)*(d+1)) :=
  Vector.ofFn fun i => Vector.ofFn fun c =>
    let n := i.val+1
    let j := c.val/(d+1)
    let k := c.val%(d+1)
    ((n^k % prime) * Checks.terms65521[n+j]!) % prime

end P10_A264947.Exclusion
