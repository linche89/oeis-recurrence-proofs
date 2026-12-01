import P10_A264947.MarkedJacobian
import P10_A264947.RationalPartials

/-! The actual marked type-4 chart in the function field of three independent
rational parameters, together with its three commuting coordinate derivations. -/
namespace P10_A264947.Type4.RationalChart
open Grid Type4Chart RowSpectrum CoordinateFrame Matrix Finset

noncomputable section

def genericColors : Fin 4 → F := normalizedColors param
def genericCoords : Axis → F := coords (e1 genericColors) (e3 genericColors) (e4 genericColors)
def genericRoot : F := colorVand genericColors

theorem generic_single_poles (i : Fin 4) : 1-simplex param i ≠ 0 :=
  (generic_marked_regular param parameterDeriv partial_param).1 i

theorem generic_root_ne : genericRoot ≠ 0 := (generic_marked_regular param parameterDeriv partial_param).2

theorem generic_second : e2 genericColors = 1 - 2*e3 genericColors-3*e4 genericColors := by
  have h := amplitude_factor param generic_single_poles
  change 2+e1 genericColors-e3 genericColors-2*e4 genericColors = ∏ i, (1+genericColors i) at h
  have prod : (∏ i : Fin 4, (1+genericColors i)) =
      1+e1 genericColors+e2 genericColors+e3 genericColors+e4 genericColors := by
    have e : e1 genericColors = genericColors 0+genericColors 1+genericColors 2+genericColors 3 := rfl
    simp only [Fin.prod_univ_four,e,e2,e3,e4]
    ring
  rw [prod] at h
  linear_combination -h

theorem generic_root_sq : genericRoot^2 = delta.eval genericCoords := by
  apply Eq.symm
  apply normalized_quartic_discriminant
  · rfl
  · exact generic_second
  · rfl
  · rfl

def axisIndex : Axis → Fin 3
  | .X => 0 | .y => 1 | .t => 2

theorem generic_parameter_jacobian :
    jacobian parameterDeriv (colorCoordinates genericColors) = markedJacobian genericColors :=
  parameter_jacobian param parameterDeriv partial_param generic_single_poles

theorem generic_jacobian_ne : (jacobian parameterDeriv (colorCoordinates genericColors)).det ≠ 0 := by
  rw [generic_parameter_jacobian]
  exact markedJacobian_ne param generic_single_poles generic_root_ne

/-- Partial differentiation with respect to X, y or t in the actual rational field. -/
def chartDeriv (a : Axis) : Derivation ℂ F F :=
  coordinate parameterDeriv (colorCoordinates genericColors) (axisIndex a)

theorem chartDeriv_coord (a i : Axis) :
    chartDeriv a (genericCoords i) = if i=a then 1 else 0 := by
  have h := coordinate_apply parameterDeriv (colorCoordinates genericColors) generic_jacobian_ne
    (axisIndex a) (axisIndex i)
  cases i <;> cases a <;> exact h

theorem generic_t_ne : genericCoords .t ≠ 0 := by
  intro hz
  have h := chartDeriv_coord .t .t
  rw [hz, map_zero] at h
  simp at h

def genericUnit : Fˣ := Units.mk0 (genericCoords .t) generic_t_ne

theorem chartDeriv_commute (a b : Axis) : Function.Commute (chartDeriv a) (chartDeriv b) :=
  coordinates_commute parameterDeriv param (colorCoordinates genericColors) partial_param
    (fun _ _ h => derivation_ext h) generic_jacobian_ne (axisIndex a) (axisIndex b)

end
end P10_A264947.Type4.RationalChart
