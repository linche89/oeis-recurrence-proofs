import P10_A264947.Type22QuadraticAmplitude
import P10_A264947.Type22RegularExact
import P10_A264947.Type22RegularCompression
import Mathlib.Algebra.Module.Rat

namespace P10_A264947.Type22.Quadratic
open Grid Hermite QuadraticChart Type4.RationalChart Mellin EulerAction
noncomputable section

variable {ι : Type*}

/-- Physical regularity of the original six-step reduction and its order-54
Euler leading divisor on every sheet of the chosen contour. -/
structure OnChart (G : Domain ι radicand) : Prop where
  regular : ∀ p, ChartRegular (atCoords (G.point p)) (G.root p)
  parameter : ∀ p, G.point p 2≠0
  leading : ∀ p, EulerAction.val (G.point p 2) Ore.leadingRow ≠ 0

def OnChart.amplitude {G : Domain ι radicand} (H : OnChart G) : G.algebra :=
  G.weight radicand_ne ampNum ampDen (fun p => (H.regular p).amplitude)

theorem OnChart.localization {G : Domain ι radicand} (H : OnChart G) :
    chartSubalgebra ℂ v root ≤ G.algebra := by
  simpa only [map_one,one_mul] using G.localization_le radicand_ne poleExpr
    (fun i j => pole_ne _ _ (H.regular i) (H.parameter i) j) 1

theorem OnChart.eval_amplitude {G : Domain ι radicand} (H : OnChart G) (p : ι) :
    G.evaluation p H.amplitude = Hermite.chartAmplitude (atCoords (G.point p)) (G.root p) :=
  G.eval_weight radicand_ne ampNum ampDen (fun i => (H.regular i).amplitude) p

private theorem ordinary_from_chart {K R : Type*} [Field K] [CharZero K] [Field R] [CharZero R]
    [Algebra K R] (P : ClosedPeriod K R) (D : Derivation K R R) (c : Axis → R) (s : R)
    (hx : ∀ j, P.dx (c j)=if j=Axis.X then 1 else 0)
    (hy : ∀ j, P.dy (c j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (c j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cy : Function.Commute D P.dy) (reg : ChartRegular c s) :
    Type4.Hermite.ExactIn (chartSubalgebra K c s) P
      (∑ k : Fin 7, (operatorCoeff k.val).eval c * D^[k.val] (chartAmplitude c s)) :=
  Hermite.ordinary_exactIn P D c s hx hy ht cx cy reg

theorem OnChart.compact_certificate {G : Domain ι radicand} (H : OnChart G) (p : ι) :
    Type4.Hermite.ExactIn G.algebra (fieldPeriod radicand_ne)
      (EulerAction.action (fieldPeriod radicand_ne) operator22.differential H.amplitude.val) := by
  let P := fieldPeriod radicand_ne
  let D := liftDeriv radicand radicand_ne (parameterDeriv 2)
  have reg := field_regular (G.point p) (G.root p) (H.regular p)
  let lc := Mellin.coefficientPoly Ore.leadingRow
  have eval (j : ι) : lc.eval (atCoords (G.point j)) ≠ 0 :=
    by rw [show lc.eval (atCoords (G.point j))=EulerAction.val (G.point j 2) Ore.leadingRow from
          Mellin.coefficientPoly_eval _ _]; exact H.leading j
  have field : lc.eval v = EulerAction.val (P.t : Cover radicand) Ore.leadingRow :=
    Mellin.coefficientPoly_eval _ _
  have hlead : EulerAction.val (P.t : Cover radicand) Ore.leadingRow≠0 := by
    rw [← field]; exact cover_nonzero_at _ _ (eval p)
  have hinv : (EulerAction.val (P.t : Cover radicand) Ore.leadingRow)⁻¹∈G.algebra := by
    rw [← field,eval_cover,← map_inv₀]
    exact G.embed_mem _ fun i => ⟨_,(chartValue (G.point i) _).inv (eval i)⟩
  have ht : (P.t : Cover radicand) ∈ G.algebra :=
    H.localization (Elliptic.coordinate_mem poleExpr v root .t)
  have tstable (f : Cover radicand) (hf : f∈G.algebra) : P.theta f∈G.algebra :=
    G.algebra.mul_mem ht (G.deriv_mem radicand_ne 2 f hf)
  have comm (d : Derivation ℂ (Cover radicand) (Cover radicand)) (dc : d (P.t : Cover radicand)=0)
      (cd : Function.Commute D d) : Function.Commute P.theta d := by
    intro a
    change (P.t:Cover radicand)*D (d a) = d ((P.t:Cover radicand)*D a)
    simp only [Derivation.leibniz,smul_eq_mul,dc,mul_zero,add_zero,cd a]
  have cx : Function.Commute D P.dx := liftDeriv_commute _ radicand_ne _ _ (partial_commute 2 0)
  have cy : Function.Commute D P.dy := liftDeriv_commute _ radicand_ne _ _ (partial_commute 2 1)
  have cert := ordinary_from_chart P D v root
    (partial_coord radicand_ne .X) (partial_coord radicand_ne .y) (partial_coord radicand_ne .t) cx cy reg
  obtain ⟨x,hx,y,hy,he⟩ := cert
  apply Ore.compressed_mem_exact G.algebra P D _ v rfl ht (fun _ => rfl)
    (comm _ P.dx_t cx) (comm _ P.dy_t cy) tstable hlead hinv
  exact ⟨x,H.localization hx,y,H.localization hy,he⟩

end
end P10_A264947.Type22.Quadratic
