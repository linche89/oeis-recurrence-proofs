import P10_A264947.QuadraticChartWeights
import P10_A264947.SpectralQuadraticFields
import P10_A264947.Type31RegularAlgebra

namespace P10_A264947.Type31.Quadratic
open Grid Hermite QuadraticChart Type4.RationalChart QuadraticAlgebra
noncomputable section

abbrev radicand := model.delta.eval chartVars
abbrev v := coverCoords radicand
/-- The archive defines omega squared as sixteen times the chart discriminant. -/
abbrev root : Cover radicand := omega/4

theorem radicand_ne : radicand ≠ 0 := by
  intro eq
  exact nonsquare31 0 (by change (0:F)^2=radicand; rw [eq]; norm_num)

private theorem omega_ne : (omega : Cover radicand)≠0 := by
  intro h
  have z := congrArg QuadraticAlgebra.im h
  simp at z

/-- Nonzero values of the actual polynomials at one regular physical point
certify all of their nonzero values in the quadratic function field. -/
theorem field_regular (q : Fin 3 → ℂ) (s : ℂ) (good : ChartRegular (atCoords q) s) :
    ChartRegular v root := by
  have en (e : Expr) (h : e.eval (atCoords q)≠0) : e.eval v≠0 := cover_nonzero_at q e h
  have sq : (omega : Cover radicand)^2 = 16 * discriminant v := by
    rw [← disc_spec,eval_cover]
    exact root_squared
  refine { root := ?_, root_ne := div_ne_zero omega_ne (by norm_num),
           G := en _ good.G, W := en _ good.W, initial_den := en _ good.initial_den,
           fden := fun k => en _ (good.fden k), bden := fun k => en _ (good.bden k),
           r := en (.var .y) good.r, t := en (.var .t) good.t, amplitude := en _ good.amplitude,
           leading := en _ good.leading, terminal := en _ good.terminal,
           relation := fun j => en _ (good.relation j) }
  change ((omega : Cover radicand)/4)^2=_
  rw [div_pow,sq]
  ring

/-- Scaling the Hermite square root by a quarter contributes a factor
of four to the physical numerator when the denominator is omega itself. -/
def weightNumerator : Expr := .mul (.const 4) (packed 6)

theorem weight_quotient {A : Type*} [Field A] [CharZero A] (c : Axis → A) (s : A) :
    chartAmplitude c s = weightNumerator.eval c / ampDen.eval c / (4*s) := by
  rw [chartAmplitude,amplitude_value]
  simp only [weightNumerator,Expr.eval,Int.cast_ofNat]
  rw [mul_div_assoc,mul_div_mul_left _ _ (show (4:A)≠0 by norm_num)]

theorem field_amplitude (good : ChartRegular v root) :
    chartAmplitude v root = weightNumerator.eval v / ampDen.eval v / (omega : Cover radicand) := by
  rw [chartAmplitude,amplitude_value]
  change (packed 6).eval v / ampDen.eval v / ((omega : Cover radicand)/4) =
    (4*(packed 6).eval v) / ampDen.eval v / (omega : Cover radicand)
  field_simp [omega_ne,good.amplitude]

end
end P10_A264947.Type31.Quadratic
