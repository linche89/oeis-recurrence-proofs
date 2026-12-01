import P10_A264947.Type211QuadraticCertificate
import P10_A264947.QuadraticChartPair
import P10_A264947.Type211TorusPairChart
import P10_A264947.Type211AdmissibleCharts
import P10_A264947.Type211TorusMellin
import P10_A264947.CompactInverseMellin
import P10_A264947.ScaledPeriod

namespace P10_A264947.Type211.Quadratic
open QuadraticChart Type4.RationalChart Mellin TorusComponents RowSpectrum RegularSpectrum CompactEuler
noncomputable section

variable {r : Fin 4 → ℝ}
private abbrev weights (r : Fin 4 → ℝ) := fun i => (r i:ℂ)

theorem joint_product (T : Admissible.JointTorus r) : ∏ i, weights r i = 1 := by
  exact_mod_cast T.product

theorem joint_colors (T : Admissible.JointTorus r) (θ : Phase) :
    Type4Chart.colorVand (torusWeights (weights r) θ) ≠ 0 := by
  obtain ⟨l,_,hs⟩ := exists_simple_roots _ _ (T.regular θ)
  exact (T.type4 θ (l 0) (hs 0)).distinct_colors

def jointChart (T : Admissible.JointTorus r) : PairChart (weights r) radicand (angularForms T.regular) :=
  actualPairChart _ (joint_product T) T.regular (joint_colors T)

theorem jointOnChart (T : Admissible.JointTorus r) : OnChart (jointChart T).domain where
  regular p := (T.regular_pairs p.val.1 p.val.2.1 p.val.2.2 p.property.2.2
    p.property.1 p.property.2.1).1.1
  g p := (T.regular_pairs p.val.1 p.val.2.1 p.val.2.2 p.property.2.2
    p.property.1 p.property.2.1).1.2.1
  s p := (T.regular_pairs p.val.1 p.val.2.1 p.val.2.2 p.property.2.2
    p.property.1 p.property.2.1).1.2.2

theorem joint_parameter (T : Admissible.JointTorus r) (p : PairPoint) (h : OnPair (weights r) p) :
    (jointChart T).point p 2 ≠ 0 := by
  have hreg := (jointOnChart T).regular ⟨p,h⟩
  intro hz
  apply hreg.r
  change -3*((jointChart T).point p 2)=0
  rw [hz,mul_zero]

def jointPeriod (T : Admissible.JointTorus r) :=
  ((jointChart T).period T.regular radicand_ne (joint_parameter T)).scaled (1/(24*Type4.angularFactor^3))

theorem joint_agrees (T : Admissible.JointTorus r) (n : ℕ) (hn : 1≤n) :
    component (weights r) 3 n = moment (jointPeriod T) n (jointOnChart T).amplitude := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  let C := jointChart T
  let H := jointOnChart T
  let nt (p : {p // OnPair (weights r) p}) := joint_parameter T p.val p.property
  obtain ⟨hx,hy,ht⟩ := C.domain.logDerivs_t radicand_ne nt
  rw [jointPeriod,moment_scaled]
  apply component_moment (joint_product T) T.regular (joint_colors T)
    (C.domain.logDerivs radicand_ne) (C.pairEvaluation radicand_ne) (C.domain.parameterUnit nt)
    hx hy ht H.amplitude
  · intro p hp
    change C.value (C.domain.coord 2) p = _
    rw [C.value_at p hp,C.domain.eval_coord]
    rfl
  · intro p hp
    change C.value H.amplitude p=_
    rw [C.value_at p hp,H.eval_amplitude]
    let w := torusWeights (weights r) p.1
    let u := p.2.1
    let v := p.2.2
    change amplitude (e1 w/u) (-3*(-(v/u)/3)) (1/u^4) / signedRoot w u v = _
    simp only [mellinWeight,pow_zero,div_one]
    rw [show -3*(-(v/u)/3)=v/u by ring]

theorem actual_compact_of_trace (T : Admissible.JointTorus r)
    (trace : ∃ bits height, Packed.checkTrace bits height 9 138 G211 S211 base211 target211=true) :
    Actual41.SatisfiesComplex Actual41.compact211 (component (weights r) 3) := by
  obtain ⟨l,hl,hs⟩ := exists_simple_roots _ _ (T.regular 0)
  let p : PairPoint := (0,l 0,l 1)
  have hp : OnPair (weights r) p := ⟨hs 0,hs 1,hl.ne (by decide)⟩
  let C := jointChart T
  let H := jointOnChart T
  have he := C.exact_restrict T.regular radicand_ne (joint_parameter T) target211 H.amplitude
    (H.compact_certificate ⟨p,hp⟩ trace)
  exact compact211_satisfies (jointPeriod T) H.amplitude he _ (joint_agrees T)

end
end P10_A264947.Type211.Quadratic
