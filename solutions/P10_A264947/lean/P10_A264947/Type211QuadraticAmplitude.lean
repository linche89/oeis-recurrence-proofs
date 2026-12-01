import P10_A264947.QuadraticChartWeights
import P10_A264947.SpectralQuadraticFields
import P10_A264947.Type211RegularAlgebra

namespace P10_A264947.Type211.Quadratic
open Grid Connection Hermite QuadraticChart Type4.RationalChart QuadraticAlgebra
noncomputable section

abbrev radicand := Connection.delta.eval chartVars
abbrev v := coverCoords radicand
abbrev root : Cover radicand := omega

theorem radicand_ne : radicand ≠ 0 := by
  intro eq
  exact nonsquare211 0 (by change (0:F)^2=radicand; rw [eq]; norm_num)

private def markedNumerator : Expr := .add (chartCoeff 18) (.mul (.var .X) (chartCoeff 19))

private theorem markedNumerator_eval {A : Type*} [Field A] (c : Axis → A) :
    markedNumerator.eval c = modeNumerator 18 (c .X) (-3*c .t) (c .y) := by
  simp only [markedNumerator,Expr.eval,chartCoeff_eval,modeNumerator]

/-- Regularity at one genuine marked pair proves that each required
polynomial is nonzero in the function field. -/
theorem field_regular (q : Fin 3 → ℂ) (s : ℂ) (good : ChartRegular (atCoords q) s) :
    ChartRegular v root := by
  have en (e : Expr) (h : e.eval (atCoords q) ≠ 0) : e.eval v ≠ 0 := cover_nonzero_at q e h
  have cn (i : ℕ) (h : chartAt (-3*(atCoords q .t)) (atCoords q .y) i≠0) :
      chartAt (-3*v .t) (v .y) i≠0 := by
    rw [← chartCoeff_eval v]
    exact en _ (by rwa [chartCoeff_eval])
  have hn : root≠0 := by
    intro h
    have e := congrArg QuadraticAlgebra.im h
    simp [root] at e
  refine { root := ?_, root_ne := hn, G := en _ good.G, wz := en _ good.wz, wt := en _ good.wt,
           initial_den := en _ good.initial_den, fden := fun k => en _ (good.fden k),
           bden := fun k => en _ (good.bden k), r := ?_, z := ?_, amplitude := cn _ good.amplitude,
           jacobian := cn _ good.jacobian, discriminant_num := cn _ good.discriminant_num,
           discriminant_den := cn _ good.discriminant_den, b1 := cn _ good.b1, br := ?_,
           br_den := cn _ good.br_den, terminal := en _ good.terminal, relation := fun j => en _ (good.relation j) }
  · rw [← delta_eval,eval_cover]
    exact root_squared
  · simpa only [Expr.eval,Int.cast_neg,Int.cast_ofNat] using
      en (.mul (.const (-3)) (.var .t)) (by simpa only [Expr.eval,Int.cast_neg,
        Int.cast_ofNat] using good.r)
  · exact en (.var .y) good.z
  · rw [← markedNumerator_eval]
    exact en _ (by rw [markedNumerator_eval]; exact good.br)

def weightNumerator : Expr :=
  let x := Expr.var Axis.X
  .add (chartCoeff 5) (.mul x (.add (chartCoeff 6) (.mul x (.add (chartCoeff 7)
    (.mul x (.add (chartCoeff 8) (.mul x (chartCoeff 9))))))))

theorem weight_quotient {A : Type*} [Field A] [CharZero A] (c : Axis → A)
    (nonzero : amplitudeDen (-3*c .t) (c .y)≠0) :
    amplitude (c .X) (-3*c .t) (c .y) = weightNumerator.eval c / (chartCoeff 10).eval c := by
  simp only [weightNumerator,Expr.eval,chartCoeff_eval,amplitude,amplitudeCoeff,quartic]
  field_simp [nonzero]
  rfl

theorem field_amplitude (good : ChartRegular v root) :
    chartAmplitude v root = weightNumerator.eval v / (chartCoeff 10).eval v / root := by
  rw [chartAmplitude,normalized_spectral_weight _ _ _ good.r good.z good.amplitude good.jacobian
    good.discriminant_num good.discriminant_den good.b1 good.br good.br_den,weight_quotient v good.amplitude]

end
end P10_A264947.Type211.Quadratic
