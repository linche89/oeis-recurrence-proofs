import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Integer certificates that an explicitly stored univariate polynomial has
no root in either of two disks, in t and in 1/t. -/
namespace P10_A264947.Type22Poles
noncomputable section

def horner : List ℤ → ℂ → ℂ
  | [], _ => 0
  | c::cs, t => c+t*horner cs t

/-- Integer upper bound for the Horner remainder at modulus at most 1/1000. -/
def majorant : List ℤ → ℕ
  | [] => 0
  | c::cs => c.natAbs+majorant cs/1000+1

def safeAtZero : List ℤ → Bool
  | [] => false
  | c::cs => if c=0 then safeAtZero cs else decide (majorant cs < 1000*c.natAbs)

def safeBoth (cs : List ℤ) := safeAtZero cs && safeAtZero cs.reverse

private theorem norm_int (c : ℤ) : ‖(c:ℂ)‖=(c.natAbs:ℝ) := by
  rw [Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]

private theorem horner_bound (cs : List ℤ) (t : ℂ) (ht : ‖t‖ ≤ 1/1000) :
    ‖horner cs t‖ ≤ (majorant cs:ℝ) := by
  induction cs with
  | nil => simp [horner,majorant]
  | cons c cs ih =>
    have hn : majorant cs < (majorant cs/1000+1)*1000 := by omega
    have hr : (majorant cs:ℝ) < ((majorant cs/1000:ℕ)+1 : ℝ)*1000 := by exact_mod_cast hn
    have hmul : ‖t‖*‖horner cs t‖ ≤ (1/1000:ℝ)*majorant cs := by gcongr
    change ‖(c:ℂ)+t*horner cs t‖ ≤ ((c.natAbs + majorant cs/1000 + 1 : ℕ) : ℝ)
    push_cast
    have htri := norm_add_le (c:ℂ) (t*horner cs t)
    rw [norm_int,norm_mul] at htri
    linarith

theorem nonzero_small (cs : List ℤ) (t : ℂ) (hn : t≠0) (ht : ‖t‖ ≤ 1/1000)
    (h : safeAtZero cs=true) : horner cs t≠0 := by
  induction cs with
  | nil => simp [safeAtZero] at h
  | cons c cs ih =>
    by_cases hc : c=0
    · subst c
      simpa [horner] using mul_ne_zero hn (ih (by simpa [safeAtZero] using h))
    · have sn : majorant cs < 1000*c.natAbs := by simpa [safeAtZero,hc] using h
      have sr : (majorant cs:ℝ) < 1000*(c.natAbs:ℝ) := by exact_mod_cast sn
      have hm : ‖t‖*‖horner cs t‖ ≤ (1/1000:ℝ)*majorant cs := by
        gcongr
        exact horner_bound cs t ht
      intro hz
      have e : (c:ℂ) = -(t*horner cs t) := by change (c:ℂ)+t*horner cs t=0 at hz; linear_combination hz
      have he := congrArg norm e
      rw [norm_int,norm_neg,norm_mul] at he
      linarith

private theorem horner_append (a b : List ℤ) (t : ℂ) :
    horner (a++b) t = horner a t+t^a.length*horner b t := by
  induction a with
  | nil => simp [horner]
  | cons c cs ih => simp only [List.cons_append,horner,ih,List.length_cons,pow_succ];ring

private theorem reciprocal (cs : List ℤ) (t : ℂ) (hn : t≠0) :
    t*horner cs.reverse t=t^cs.length*horner cs t⁻¹ := by
  induction cs with
  | nil => simp [horner]
  | cons c cs ih =>
    simp only [List.reverse_cons,horner_append,List.length_reverse,List.length_cons,pow_succ,horner,mul_zero,add_zero]
    rw [mul_add,ih]
    field_simp [hn]
    ring

theorem nonzero (cs : List ℤ) (t : ℂ) (hn : t≠0)
    (ht : ‖t‖ ≤ 1/1000 ∨ 1000 ≤ ‖t‖) (h : safeBoth cs=true) : horner cs t≠0 := by
  obtain ⟨hs,hl⟩ := Bool.and_eq_true_iff.mp h
  rcases ht with hsmall|hlarge
  · exact nonzero_small cs t hn hsmall hs
  · have ht' : ‖t⁻¹‖ ≤ 1/1000 := by
      rw [norm_inv, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hlarge
    have hz := nonzero_small cs.reverse t⁻¹ (inv_ne_zero hn) ht' hl
    have he := reciprocal cs.reverse t hn
    rw [List.reverse_reverse] at he
    intro hzero
    rw [hzero,mul_zero] at he
    exact (mul_ne_zero (pow_ne_zero _ hn) hz) he.symm

end
end P10_A264947.Type22Poles
