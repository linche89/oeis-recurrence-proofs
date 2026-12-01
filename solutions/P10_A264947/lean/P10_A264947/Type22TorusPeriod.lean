import P10_A264947.Type22PhysicalForms
import P10_A264947.Type211AngularGradient
import P10_A264947.SpectralQuadraticFields
import P10_A264947.QuadraticChartPair
import P10_A264947.QuadraticChartWeights
import P10_A264947.Type22Amplitude

namespace P10_A264947.Type22.Physical
open RegularSpectrum RowSpectrum TracePullback Type211 Grid QuadraticChart Type4.RationalChart Type22Chart

noncomputable section
variable {r : Fin 4 → ℂ}

abbrev radicand : F := Type22.delta.eval chartVars
theorem radicand_ne : radicand ≠ 0 := by
  intro h
  exact nonsquare22 0 (by change (0:F)^2=radicand; rw [h]; norm_num)

def signValue (w : Fin 4 → ℂ) (u v : ℂ) := 4*(Type4Chart.colorVand w/(u*v)^3)
def signed (r : Fin 4 → ℂ) (p : PairPoint) := signValue (torusWeights r p.1) p.2.1 p.2.2

theorem signed_ne (T : Torus r) (p : PairPoint) (hp : OnPair r p) : signed r p ≠ 0 :=
  mul_ne_zero (by norm_num) (div_ne_zero (T.vand p.1) (pow_ne_zero _ (product_ne p hp)))

theorem signed_value (T : Torus r) (p : PairPoint) (hp : OnPair r p) :
    HasValue (point T p) radicand ((signed r p)^2) := by
  let w := torusWeights r p.1
  have prodW : e4 w=1 := by simpa only [w,e4,Fin.prod_univ_four] using prod_torusWeights r T.product p.1
  have hs := signed_delta w p.2.1 p.2.2 hp.2.2 hp.1 hp.2.1 prodW (sum_ne T p hp)
  have h := chartValue (point T p) Type22.delta
  rw [(Type22.chart_values _).1] at h
  have sq : (signed r p)^2 =
      16*Type22Chart.delta (atCoords (point T p) .X) (atCoords (point T p) .y) (atCoords (point T p) .t) := by
    rw [point_eq T p]
    change (4*(Type4Chart.colorVand w/(p.2.1*p.2.2)^3))^2=16*_
    rw [mul_pow,hs]
    norm_num
    rfl
  rwa [sq]

private def colorJet (r : Fin 4 → ℂ) (j : Fin 4) : PairFirst r where
  val p := torusWeights r p.1 j
  d k p := angleVelocity k (torusWeights r p.1) j
  regular p _ := (((continuous_apply j).comp (continuous_torusWeights r)).comp continuous_fst).continuousAt
  regular_d k p _ := continuousAt_const.mul
    ((((continuous_apply j).comp (continuous_torusWeights r)).comp continuous_fst).continuousAt)
  gradient k θ x _ _ _ _ _ := hasDerivAt_weight_angle r θ k j x

private def signJet (T : Torus r) : PairFirst r :=
  let c := colorJet r
  let V := ((((((c 0).sub (c 1)).mul ((c 0).sub (c 2))).mul ((c 0).sub (c 3))).mul
      ((c 1).sub (c 2))).mul ((c 1).sub (c 3))).mul ((c 2).sub (c 3))
  let Z := (invProductJet T).first
  (PairFirst.left (First.const 4)).mul (V.mul ((Z.mul Z).mul Z))

private theorem signJet_eq (T : Torus r) : (signJet T).val = signed r := by
  funext p
  let V := Type4Chart.colorVand (torusWeights r p.1)
  let z := p.2.1*p.2.2
  change 4*(V*((z⁻¹*z⁻¹)*z⁻¹))=4*(V/z^3)
  rw [div_eq_mul_inv, ← inv_pow]
  ring

def markedChart (T : Torus r) : PairChart r radicand (forms T) where
  point := point T
  root := signed r
  discr := signed_value T
  root_ne := signed_ne T
  point_cont := point_continuous T
  root_cont := (signJet_eq T) ▸ (signJet T).regular
  point_grad := point_speed T
  root_grad := pair_square_gradient T.regular (point T)
    (fun k p => pairSpeeds (forms T) (point T) p k) (signed r) (signJet T).d radicand
    (signed_value T) (signed_ne T) (point_speed T) ((signJet_eq T) ▸ (signJet T).gradient)

def closedPeriod (T : Torus r) : Mellin.ClosedPeriod ℂ (markedChart T).domain.algebra :=
  (markedChart T).period T.regular radicand_ne (t_ne T)

private theorem amplitude_denominator (T : Torus r) (p : {p // OnPair r p}) :
    Type22.ampDen.eval (atCoords ((markedChart T).domain.point p)) ≠ 0 := by
  obtain ⟨hy,hh⟩ := nonzero_factors T p.val p.property
  change Type22.ampDen.eval (atCoords (point T p.val)) ≠ 0
  rw [(Type22.chart_values _).2.2.1,point_eq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)) hh

def amplitude (T : Torus r) : (markedChart T).domain.algebra :=
  (markedChart T).domain.weight radicand_ne Type22.ampNum Type22.ampDen (amplitude_denominator T)

theorem amplitude_value (T : Torus r) (p : PairPoint) (hp : OnPair r p) :
    (markedChart T).value (amplitude T) p =
    Type22Chart.formNumerator (point T p 0) (point T p 1) (point T p 2)/
      (Type4Chart.colorVand (torusWeights r p.1)/(p.2.1*p.2.2)^3)/4 := by
  rw [(markedChart T).value_at p hp,amplitude,Domain.eval_weight]
  exact Type22.physical_amplitude (atCoords (point T p)) _

end
end P10_A264947.Type22.Physical
