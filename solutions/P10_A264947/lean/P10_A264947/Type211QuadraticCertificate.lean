import P10_A264947.Type211QuadraticAmplitude
import P10_A264947.Type211CompactBridge
import P10_A264947.Type211AdmissibleArchive

namespace P10_A264947.Type211.Quadratic
open Grid Connection Hermite QuadraticChart Type4.RationalChart CompactEuler Mellin
noncomputable section

variable {ι : Type*}

structure OnChart (G : Domain ι radicand) : Prop where
  regular : ∀ p, ChartRegular (atCoords (G.point p)) (G.root p)
  g : ∀ p, EulerAction.val (G.point p 2) G211 ≠ 0
  s : ∀ p, EulerAction.val (G.point p 2) S211 ≠ 0

def OnChart.amplitude {G : Domain ι radicand} (H : OnChart G) : G.algebra :=
  G.weight radicand_ne weightNumerator (chartCoeff 10)
    (fun p => by rw [chartCoeff_eval]; exact (H.regular p).amplitude)

theorem OnChart.localization {G : Domain ι radicand} (H : OnChart G) :
    chartSubalgebra ℂ v root ≤ G.algebra := by
  simpa only [map_one,one_mul] using G.localization_le radicand_ne poleExpr
    (fun i j => pole_ne _ _ (H.regular i) j) 1

theorem OnChart.eval_amplitude {G : Domain ι radicand} (H : OnChart G) (p : ι) :
    G.evaluation p H.amplitude =
      Type211.amplitude (G.point p 0) (-3*G.point p 2) (G.point p 1)/G.root p := by
  rw [OnChart.amplitude,G.eval_weight,← weight_quotient _ (H.regular p).amplitude]
  rfl

theorem OnChart.compact_certificate {G : Domain ι radicand} (H : OnChart G) (p : ι)
    (trace : ∃ bits height, Packed.checkTrace bits height 9 138 G211 S211 base211 target211=true) :
    Type4.Hermite.ExactIn G.algebra (fieldPeriod radicand_ne)
      (EulerAction.action (fieldPeriod radicand_ne) target211 H.amplitude.val) := by
  let P := fieldPeriod radicand_ne
  let D := liftDeriv radicand radicand_ne (parameterDeriv 2)
  have reg := field_regular (G.point p) (G.root p) (H.regular p)
  have denominator (cs : List ℤ) (hn : ∀ i, EulerAction.val (G.point i 2) cs ≠ 0) :
      EulerAction.val (P.t : Cover radicand) cs ≠ 0 ∧
      (EulerAction.val (P.t : Cover radicand) cs)⁻¹ ∈ G.algebra := by
    let e := Type211.Admissible.scalarExpr cs
    have eval (i : ι) : e.eval (atCoords (G.point i)) ≠ 0 := by
      rw [Type211.Admissible.scalarExpr_eval]
      exact hn i
    have field : e.eval v = EulerAction.val (P.t : Cover radicand) cs :=
      Type211.Admissible.scalarExpr_eval v cs
    rw [← field]
    refine ⟨cover_nonzero_at _ _ (eval p), ?_⟩
    rw [eval_cover,← map_inv₀]
    exact G.embed_mem _ fun i => ⟨_,(chartValue (G.point i) _).inv (eval i)⟩
  obtain ⟨hg,ig⟩ := denominator G211 H.g
  obtain ⟨hs,is'⟩ := denominator S211 H.s
  have cert := Hermite.compact_exactIn_of_trace trace G.algebra P D v root
    (partial_coord radicand_ne .X) (partial_coord radicand_ne .y) (partial_coord radicand_ne .t)
    (liftDeriv_commute _ radicand_ne _ _ (partial_commute 2 0))
    (liftDeriv_commute _ radicand_ne _ _ (partial_commute 2 1))
    (fun _ => rfl) rfl reg H.localization (fun a h => G.deriv_mem radicand_ne 2 a h) hg hs ig is'
  rwa [field_amplitude reg] at cert

end
end P10_A264947.Type211.Quadratic
