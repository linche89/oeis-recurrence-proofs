import P10_A264947.Type4ClosedChart
import P10_A264947.Type4PeriodModel
import P10_A264947.Type4OperatorChecks
import P10_A264947.AdmissibleTorus

namespace P10_A264947.Type4.RationalChart
open Admissible TorusComponents Mellin
noncomputable section

/-- The order-five recurrence holds for the actual fourth-power torus
component on every contour on which its algebraic primitives are regular. -/
theorem actual_type4_recurrence (r : Fin 4 → ℂ) (hr : ∏ i, r i = 1)
    (reg : TorusComponents.IsRegular r) (sheets : Sheets r) : PositiveRec Checks.rec4 (component r 0) := by
  obtain ⟨m⟩ := model_on_chart ore4_identity r hr reg sheets
    (TracePullback.type4Chart reg) (TracePullback.type4Chart_J reg)
  exact type4_positive m mellin4_conversion

/-- The contour can also avoid any prescribed finite set of nonzero Laurent
divisors, allowing the other spectral components to use the same radii. -/
theorem exists_type4_recurrence_torus (ps : Finset Laurent3) (hp : ∀ p ∈ ps, p ≠ 0) :
    ∃ r : Fin 4 → ℝ, (∀ i, 0 < r i) ∧ ∏ i, r i = 1 ∧ Avoids r ps ∧
      TorusComponents.IsRegular (fun i => (r i : ℂ)) ∧ PositiveRec Checks.rec4 (component (fun i => (r i : ℂ)) 0) ∧
      ∀ n : ℕ, 0 < n → (a n : ℂ) = ∑ j, component (fun i => (r i : ℂ)) j n := by
  obtain ⟨r, hr, hm, ha, reg, sheets, hsum⟩ := exists_regular_sheets ps hp
  have hprod : ∏ i, (r i : ℂ) = 1 := by exact_mod_cast hm
  exact ⟨r, hr, hm, ha, reg, actual_type4_recurrence _ hprod reg sheets, hsum⟩

theorem order41_of_three_on_sheet_torus (r : Fin 4 → ℂ) (hr : ∏ i, r i = 1)
    (reg : TorusComponents.IsRegular r) (sheets : Sheets r)
    (h31 : Actual41.SatisfiesComplex Actual41.compact31 (component r 1))
    (h22 : Actual41.SatisfiesComplex Checks.rec22 (component r 2))
    (h211 : Actual41.SatisfiesComplex Actual41.compact211 (component r 3)) :
    Actual41.CountRecurrence := by
  apply Admissible.countRecurrence_on_regular_torus r hr reg _ h31 h22 h211
  intro n hn
  exact actual_type4_recurrence r hr reg sheets n (by omega)

end
end P10_A264947.Type4.RationalChart
