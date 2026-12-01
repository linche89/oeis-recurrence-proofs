import P10_A264947.Type31QuadraticCertificate
import P10_A264947.Type31TorusPairChart
import P10_A264947.Type211AdmissibleCharts
import P10_A264947.Type31AngularMoment
import P10_A264947.CompactInverseMellin
import P10_A264947.ScaledPeriod
import P10_A264947.QuadraticChartPair

namespace P10_A264947.Type31.Quadratic
open Type211 (OnPair PairPoint)
open Grid QuadraticChart Type4.RationalChart Mellin TorusComponents RowSpectrum RegularSpectrum CompactEuler
noncomputable section

variable {r : Fin 4 → ℝ}
private abbrev weights (r : Fin 4 → ℝ) := fun i => (r i:ℂ)

theorem joint_product (T : Type211.Admissible.JointTorus r) : ∏ i, weights r i = 1 := by
  exact_mod_cast T.product

theorem joint_colors (T : Type211.Admissible.JointTorus r) (θ : Phase) :
    Type4Chart.colorVand (torusWeights (weights r) θ) ≠ 0 := by
  obtain ⟨l,_,hs⟩ := exists_simple_roots _ _ (T.regular θ)
  exact (T.type4 θ (l 0) (hs 0)).distinct_colors

def jointChart (T : Type211.Admissible.JointTorus r) : PairChart (weights r) radicand (angularForms T.regular) :=
  actualPairChart _ (joint_product T) T.regular (joint_colors T)

private theorem physical_regular (T : Type211.Admissible.JointTorus r) (p : PairPoint)
    (hp : OnPair (weights r) p) :
    let w := torusWeights (weights r) p.1
    let u := p.2.1
    let b := p.2.2
    Hermite.ChartRegular (coordinates (e1 w) u b) (signedRoot w u b/4) ∧
      EulerAction.val (1/(u^3*b)) G31≠0 ∧ EulerAction.val (1/(u^3*b)) S31≠0 := by
  let w := torusWeights (weights r) p.1
  have ru : p.2.1^4=e2 w*p.2.1^2+2*e3 w*p.2.1+3 := hp.1
  have rv : p.2.2^4=e2 w*p.2.2^2+2*e3 w*p.2.2+3 := hp.2.1
  have hu : p.2.1 ≠ 0 := by intro h; norm_num [h] at ru
  have hV : p.2.2 ≠ 0 := by intro h; norm_num [h] at rv
  have he := (T.regular_pairs p.1 p.2.1 p.2.2 hp.2.2 ru rv).2
  change Hermite.ChartRegular (coordinates (e1 w) p.2.1 p.2.2) (signedRoot w p.2.1 p.2.2/4) ∧ _
  rw [signedRoot_eq _ _ _ hu hV,show 4*Type4Chart.colorVand (fun i => w i/p.2.1)/4 =
    Type4Chart.colorVand (fun i => w i/p.2.1) by ring]
  exact he

theorem jointOnChart (T : Type211.Admissible.JointTorus r) : OnChart (jointChart T).domain where
  regular p := (physical_regular T p.val p.property).1
  g p := (physical_regular T p.val p.property).2.1
  s p := (physical_regular T p.val p.property).2.2

theorem joint_parameter (T : Type211.Admissible.JointTorus r) (p : PairPoint) (h : OnPair (weights r) p) :
    (jointChart T).point p 2 ≠ 0 := ((jointOnChart T).regular ⟨p,h⟩).t

def jointPeriod (T : Type211.Admissible.JointTorus r) :=
  ((jointChart T).period T.regular radicand_ne (joint_parameter T)).scaled (1/(24*Type4.angularFactor^3))

theorem joint_agrees (T : Type211.Admissible.JointTorus r) (n : ℕ) (hn : 1≤n) :
    component (weights r) 1 n = moment (jointPeriod T) n (jointOnChart T).amplitude := by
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
    change spectralWeight (coordinates (e1 w) u v)/(signedRoot w u v/4) = mellinWeight w 0 u v
    have ru : u^4=e2 w*u^2+2*e3 w*u+3 := hp.1
    have rv : v^4=e2 w*v^2+2*e3 w*v+3 := hp.2.1
    have hu : u ≠ 0 := by intro h; norm_num [h] at ru
    have hb : v ≠ 0 := by intro h; norm_num [h] at rv
    have rootScale : signedRoot w u v/4 = Type4Chart.colorVand (fun i => w i/u) := by
      rw [signedRoot_eq w u v hu hb]
      ring
    rw [rootScale]
    simp only [mellinWeight,pow_zero,one_mul]

theorem actual_compact_of_data (T : Type211.Admissible.JointTorus r)
    (data : ∃ num remn, EvaluatedData ((fieldPeriod radicand_ne).t : Cover radicand) 16 234 G31 S31
      (Packed.lrow base31) (Packed.lrow target31) num remn) :
    Actual41.SatisfiesComplex Actual41.compact31 (component (weights r) 1) := by
  obtain ⟨l,hl,hs⟩ := exists_simple_roots _ _ (T.regular 0)
  let p : PairPoint := (0,l 0,l 1)
  have hp : OnPair (weights r) p := ⟨hs 0,hs 1,hl.ne (by decide)⟩
  let C := jointChart T
  let H := jointOnChart T
  have he := C.exact_restrict T.regular radicand_ne (joint_parameter T) target31 H.amplitude
    (H.compact_certificate ⟨p,hp⟩ data)
  exact compact31_satisfies (jointPeriod T) H.amplitude he _ (joint_agrees T)

end
end P10_A264947.Type31.Quadratic
