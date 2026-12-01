import P10_A264947.MellinType4
import P10_A264947.TorusComponents

namespace P10_A264947.Mellin
open Finset Checks Actual41 TorusComponents

/-- The original component table is asserted on all positive input indices. -/
def PositiveRec (rows : List (List ℤ)) (c : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ j ∈ range rows.length, (evalRow (rows.getD j []) n : ℚ) • c (n+j) = 0

/-- Realization of the concrete fourth-power orbit as moments of the normalized type-4
amplitude. The transverse differential identity is for the tabulated Euler operator. -/
structure Type4Model (c : ℕ → ℂ) where
  Carrier : Type
  [ringInst : CommRing Carrier]
  [algInst : Algebra ℂ Carrier]
  period : ClosedPeriod ℂ Carrier
  amplitude : Carrier
  agrees : ∀ n : ℕ, 1 ≤ n → c n = moment period n amplitude
  certificate : type4_exact period amplitude

theorem type4_positive {c : ℕ → ℂ} (M : Type4Model c) (check : mellin4_check=true) :
    PositiveRec rec4 c := by
  let _ := M.ringInst
  let _ := M.algInst
  intro n hn
  have shape : rec4.length=6 := by
    have h : (rec4.length==6)=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).2
    exact of_decide_eq_true h
  rw [shape, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => (evalRow (rec4.getD j []) n : ℚ) • c (n+j))]
  have h := type4_recurrence check M.period M.amplitude M.certificate n
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [M.agrees _ (by omega)]
  simp [Algebra.smul_def]

theorem geometric_positive : PositiveRec rec1111 (component baseRadii 4) := by
  intro n hn
  have step := last_step baseRadii baseRadii_prod base_regular n hn
  simp [rec1111, evalRow, Finset.sum_range_succ, Algebra.smul_def]
  linear_combination step

/-- The checked Mellin transform can also be used directly in the modern order-41 proof. -/
theorem order41_of_type4_model (M : Type4Model (component baseRadii 0))
    (check : mellin4_check=true)
    (h31 : SatisfiesComplex compact31 (component baseRadii 1))
    (h22 : SatisfiesComplex rec22 (component baseRadii 2))
    (h211 : SatisfiesComplex compact211 (component baseRadii 3)) :
    CountRecurrence := by
  have hr : SatisfiesComplex rec4 (component baseRadii 0) := fun n hn =>
    type4_positive M check n (by omega)
  exact countRecurrence_of_four_periods hr h31 h22 h211

end P10_A264947.Mellin
