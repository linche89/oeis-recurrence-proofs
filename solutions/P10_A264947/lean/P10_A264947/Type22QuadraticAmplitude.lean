import P10_A264947.QuadraticChartWeights
import P10_A264947.SpectralQuadraticFields
import P10_A264947.Type22HermiteAssembly

namespace P10_A264947.Type22.Quadratic
open Grid Hermite QuadraticChart Type4.RationalChart QuadraticAlgebra
noncomputable section

abbrev radicand := Type22.delta.eval chartVars
abbrev v := coverCoords radicand
abbrev root : Cover radicand := omega

theorem radicand_ne : radicand ≠ 0 := by
  intro eq
  exact nonsquare22 0 (by change (0:F)^2=radicand; rw [eq]; norm_num)

/-- All necessary divisors are nonzero in the function field as soon as
one specialization of the normalized, four-times physical root is regular. -/
theorem field_regular (q : Fin 3 → ℂ) (s : ℂ) (good : ChartRegular (atCoords q) s) :
    ChartRegular v root := by
  have en (e : Expr) (h : e.eval (atCoords q) ≠ 0) : e.eval v ≠ 0 := cover_nonzero_at q e h
  have hn : root≠0 := by
    intro h
    have eq := congrArg QuadraticAlgebra.im h
    simp [root] at eq
  refine {
    root := ?_
    root_ne := hn
    yne := en (.var .y) good.yne
    G := en _ good.G
    wz := en _ good.wz
    wt := en _ good.wt
    initial_den := en _ good.initial_den
    fden := fun k => en _ (good.fden k)
    bden := fun k => en _ (good.bden k)
    leading := en _ good.leading
    amplitude := en _ good.amplitude
    terminal := en _ good.terminal
    relation := fun k => en _ (good.relation k) }
  rw [eval_cover]
  exact root_squared

theorem field_amplitude :
    Hermite.chartAmplitude v root = ampNum.eval v / ampDen.eval v / root := rfl

end
end P10_A264947.Type22.Quadratic
