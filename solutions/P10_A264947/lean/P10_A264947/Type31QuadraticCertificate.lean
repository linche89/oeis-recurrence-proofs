import P10_A264947.Type31QuadraticAmplitude
import P10_A264947.Type31CompactBridge
import P10_A264947.Type211AdmissibleArchive

namespace P10_A264947.Type31.Quadratic
open Grid Hermite QuadraticChart Type4.RationalChart CompactEuler Mellin
noncomputable section

variable {ι : Type*}

structure OnChart (G : Domain ι radicand) : Prop where
  regular : ∀ p, ChartRegular (atCoords (G.point p)) (G.root p/4)
  g : ∀ p, EulerAction.val (G.point p 2) G31 ≠ 0
  s : ∀ p, EulerAction.val (G.point p 2) S31 ≠ 0

def OnChart.amplitude {G : Domain ι radicand} (H : OnChart G) : G.algebra :=
  G.weight radicand_ne weightNumerator ampDen (fun p => (H.regular p).amplitude)

theorem OnChart.localization {G : Domain ι radicand} (H : OnChart G) :
    chartSubalgebra ℂ v root ≤ G.algebra := by
  have scale : algebraMap ℂ (Cover radicand) (1/4) * QuadraticAlgebra.omega = root := by
    rw [map_div₀,map_one,map_ofNat]
    unfold root
    ring
  rw [← scale]
  exact G.localization_le radicand_ne poleExpr (fun i j => pole_ne _ _ (H.regular i) j) (1/4)

theorem OnChart.eval_amplitude {G : Domain ι radicand} (H : OnChart G) (p : ι) :
    G.evaluation p H.amplitude =
      spectralWeight (atCoords (G.point p))/(G.root p/4) := by
  rw [OnChart.amplitude,G.eval_weight,amplitude_value]
  change (4*(packed 6).eval (atCoords (G.point p)))/ampDen.eval (atCoords (G.point p))/G.root p = _
  field_simp [G.root_ne p,(H.regular p).amplitude]

theorem OnChart.compact_certificate {G : Domain ι radicand} (H : OnChart G) (p : ι)
    (data : ∃ num remn, EvaluatedData ((fieldPeriod radicand_ne).t : Cover radicand) 16 234 G31 S31
      (Packed.lrow base31) (Packed.lrow target31) num remn) :
    Type4.Hermite.ExactIn G.algebra (fieldPeriod radicand_ne)
      (EulerAction.action (fieldPeriod radicand_ne) target31 H.amplitude.val) := by
  let P := fieldPeriod radicand_ne
  let D := liftDeriv radicand radicand_ne (parameterDeriv 2)
  have reg := field_regular (G.point p) (G.root p/4) (H.regular p)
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
  obtain ⟨hg,ig⟩ := denominator G31 H.g
  obtain ⟨hs,is'⟩ := denominator S31 H.s
  have cert := Hermite.compact_exactIn_of_data G.algebra P D v root
    (partial_coord radicand_ne .X) (partial_coord radicand_ne .y) (partial_coord radicand_ne .t)
    (liftDeriv_commute _ radicand_ne _ _ (partial_commute 2 0))
    (liftDeriv_commute _ radicand_ne _ _ (partial_commute 2 1))
    (fun _ => rfl) rfl reg H.localization (fun a h => G.deriv_mem radicand_ne 2 a h) hg hs ig is' data
  rwa [field_amplitude reg] at cert

end
end P10_A264947.Type31.Quadratic
