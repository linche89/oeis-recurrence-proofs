import P10_A264947.Type22QuadraticCertificate
import P10_A264947.Type22TorusPeriod
import P10_A264947.Type22HermiteRegular
import P10_A264947.Type211AdmissibleTorus
import P10_A264947.MellinRegroup

namespace P10_A264947.Type22.Quadratic
open Grid RowSpectrum RegularSpectrum TorusComponents QuadraticChart Type4.RationalChart Mellin EulerAction Type22Chart
noncomputable section

variable {r : Fin 4 → ℂ}

theorem physicalOnChart (T : Physical.Torus r) : OnChart (Physical.markedChart T).domain := by
  refine ⟨?_,fun p => Physical.t_ne T p.val p.property,?_⟩
  · rintro ⟨p,hp⟩
    let w := torusWeights r p.1
    have hw : e4 w=1 := by simpa only [w,e4,Fin.prod_univ_four] using prod_torusWeights r T.product p.1
    change Hermite.ChartRegular (atCoords (Physical.point T p)) (Physical.signed r p)
    have coords_eq (x y t : ℂ) : atCoords ![x,y,t] = coords x y t := by funext j; cases j <;> rfl
    rw [Physical.point_eq,coords_eq]
    exact Hermite.physical_regular_of_gap w hw (T.regular p.1) (T.vand p.1) (T.gap p.1) hp.2.2 hp.1 hp.2.1
  · rintro ⟨p,hp⟩
    let w := torusWeights r p.1
    let z := p.2.1*p.2.2
    have hz : z≠0 := Physical.product_ne p hp
    have gap := mellin_parameter_gap (e2 w) (e3 w) z hz
      (product_resolvent (Physical.third_ne T p.1) hp.2.2 hp.1 hp.2.1).2.2 (T.gap p.1)
    change EulerAction.val (Physical.point T p 2) Ore.leadingRow ≠ 0
    apply Ore.leading_regular _ (Physical.t_ne T p hp)
    rw [Physical.point_eq]
    exact gap

theorem compact_on_contour (T : Physical.Torus r) :
    operator22.exactOn (Physical.closedPeriod T) (Physical.amplitude T) := by
  obtain ⟨l,hl,hs⟩ := exists_simple_roots _ _ (T.regular 0)
  let p : Type211.PairPoint := (0,l 0,l 1)
  have hp : Type211.OnPair r p := ⟨hs 0,hs 1,hl.ne (by decide)⟩
  let C := Physical.markedChart T
  let H := physicalOnChart T
  have he := C.exact_restrict T.regular radicand_ne (Physical.t_ne T) operator22.differential H.amplitude
    (H.compact_certificate ⟨p,hp⟩)
  change Exact (Physical.closedPeriod T)
    (action (Physical.closedPeriod T) operator22.differential (Physical.amplitude T)) at he
  apply operator22.exactOn_of_differential regroup22
  let P := Physical.closedPeriod T
  let f := Physical.amplitude T
  simp only [show operator22.kind ≠ .ordinary from by decide,if_false]
  let row (i : ℕ) := EulerAction.val (P.t:(Physical.markedChart T).domain.algebra)
    (operator22.differential.getD i []) * P.theta^[i] f
  change Exact P (∑ k : Fin operator22.differential.length, row k.val)
  rw [Fin.sum_univ_eq_sum_range row]
  exact he

theorem torusOfJoint {a : Fin 4 → ℝ} (T : Type211.Admissible.JointTorus a) :
    Physical.Torus (fun i => (a i:ℂ)) where
  regular := T.regular
  product := by exact_mod_cast T.product
  vand θ := by
    obtain ⟨l,_,hl⟩ := exists_simple_roots _ _ (T.regular θ)
    exact (T.type4 θ (l 0) (hl 0)).distinct_colors
  gap := Type22Chart.pairGap_large_radii a T.positive T.product T.large

end
end P10_A264947.Type22.Quadratic
