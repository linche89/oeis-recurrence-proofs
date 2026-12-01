import P10_A264947.Type211TorusSign
import P10_A264947.Type211AngularForms
import P10_A264947.QuadraticChartField
import P10_A264947.Type211Connection
import P10_A264947.Type4Specialization

namespace P10_A264947.Type211
open RegularSpectrum RowSpectrum QuadraticChart Type4.RationalChart Grid
open scoped Topology ContDiff
noncomputable section

def physicalPoint (w : Fin 4 → ℂ) (u v : ℂ) : Fin 3 → ℂ :=
  ![e1 w/u,1/u^4,-(v/u)/3]

def physicalSpeeds (w : Fin 4 → ℂ) (u v : ℂ) (k : Fin 3) : Fin 3 → ℂ :=
  ![angleMatrix w u v 0 k,angleMatrix w u v 1 k,physicalPoint w u v 2 * angleMatrix w u v 2 k]

theorem point_continuous (r : Fin 4 → ℂ) (p : PairPoint) (hu : p.2.1≠0) :
    ContinuousAt (fun y : PairPoint => physicalPoint (torusWeights r y.1) y.2.1 y.2.2) p := by
  have hc (j : Fin 4) : ContinuousAt (fun y : PairPoint => torusWeights r y.1 j) p :=
    ((continuous_apply j).comp ((continuous_torusWeights r).comp continuous_fst)).continuousAt
  have a : ContinuousAt (fun y : PairPoint => e1 (torusWeights r y.1)) p :=
    (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  have U : ContinuousAt (fun y : PairPoint => y.2.1) p := (continuous_fst.comp continuous_snd).continuousAt
  have V : ContinuousAt (fun y : PairPoint => y.2.2) p := (continuous_snd.comp continuous_snd).continuousAt
  apply continuousAt_pi.mpr
  intro j
  fin_cases j
  · exact a.div U hu
  · exact continuousAt_const.div (U.pow 4) (pow_ne_zero _ hu)
  · exact ((V.div U hu).neg).div_const _

theorem point_speeds (r : Fin 4 → ℂ) (θ : Phase) (k : Fin 3) (x : ℝ) (u v : ℝ → ℂ)
    (hu : u x≠0) (hv : v x≠0)
    (du : HasDerivAt u (Type4.rootSpeed (torusWeights r (angleShift k x+θ)) (u x) k) x)
    (dv : HasDerivAt v (Type4.rootSpeed (torusWeights r (angleShift k x+θ)) (v x) k) x) :
    let w := fun t => torusWeights r (angleShift k t+θ)
    ∀ j, HasDerivAt (fun t => physicalPoint (w t) (u t) (v t) j)
      (physicalSpeeds (w x) (u x) (v x) k j) x := by
  let w := fun t => torusWeights r (angleShift k t+θ)
  let U := Type4.rootSpeed (w x) (u x) k
  let V := Type4.rootSpeed (w x) (v x) k
  have a := (hasDerivAt_elementary_angle r θ k x).1
  change ∀ j, HasDerivAt (fun t => physicalPoint (w t) (u t) (v t) j) (physicalSpeeds (w x) (u x) (v x) k j) x
  intro j
  fin_cases j
  · apply (a.div du hu).congr_deriv
    change (e1Velocity k (w x)*u x - e1 (w x)*U)/(u x)^2 =
      (e1Velocity k (w x)-(e1 (w x)/u x)*U)/(u x)
    field_simp [hu] <;> ring
  · apply ((hasDerivAt_const x (1:ℂ)).div (du.fun_pow 4) (pow_ne_zero _ hu)).congr_deriv
    change (0*(u x)^4-1*((4:ℂ)*(u x)^3*U))/((u x)^4)^2 = -4*(1/(u x)^4)*U/u x
    field_simp [hu] <;> ring
  · apply ((dv.div du hu).neg.div_const (3:ℂ)).congr_deriv
    change -((V*u x-v x*U)/(u x)^2)/3 =
      (-(v x/u x)/3)*((V-(v x/u x)*U)/((v x/u x)*u x))
    field_simp [hu,hv] <;> ring

private def ambientSigned (p : (Fin 4 → ℂ) × ℂ × ℂ) := signedRoot p.1 p.2.1 p.2.2

set_option backward.isDefEq.respectTransparency false in
private theorem ambient_differentiable (w : Fin 4 → ℂ) (u v : ℂ) (hu : u≠0) :
    DifferentiableAt ℝ ambientSigned (w,u,v) := by
  let p : (Fin 4 → ℂ) × ℂ × ℂ := (w,u,v)
  have U : DifferentiableAt ℝ (fun a : (Fin 4 → ℂ) × ℂ × ℂ => a.2.1) p := by fun_prop
  have V : DifferentiableAt ℝ (fun a : (Fin 4 → ℂ) × ℂ × ℂ => a.2.2) p := by fun_prop
  have W (j : Fin 4) : DifferentiableAt ℝ (fun a : (Fin 4 → ℂ) × ℂ × ℂ => a.1 j) p := by fun_prop
  have iu : DifferentiableAt ℝ (fun a : (Fin 4 → ℂ) × ℂ × ℂ => (a.2.1)⁻¹) p := U.inv hu
  have col (j : Fin 4) : DifferentiableAt ℝ (fun a : (Fin 4 → ℂ) × ℂ × ℂ => a.1 j/a.2.1) p := by
    simpa only [div_eq_mul_inv] using (W j).fun_mul iu
  have ratio : DifferentiableAt ℝ (fun a : (Fin 4 → ℂ) × ℂ × ℂ => a.2.2/a.2.1) p := by
    simpa only [div_eq_mul_inv] using V.fun_mul iu
  unfold ambientSigned signedRoot Type4Chart.colorVand
  dsimp only
  exact ((differentiableAt_const (4:ℂ)).mul (ratio.pow 3)).mul (((((((col 0).sub (col 1)).mul
    ((col 0).sub (col 2))).mul ((col 0).sub (col 3))).mul ((col 1).sub (col 2))).mul
    ((col 1).sub (col 3))).mul ((col 2).sub (col 3)))

theorem sign_continuous (r : Fin 4 → ℂ) (p : PairPoint) (hu : p.2.1≠0) :
    ContinuousAt (fun y : PairPoint => signedRoot (torusWeights r y.1) y.2.1 y.2.2) p :=
  ContinuousAt.comp (f := fun y : PairPoint => (torusWeights r y.1,y.2.1,y.2.2)) (x := p)
    (ambient_differentiable _ _ _ hu).continuousAt
    (((continuous_torusWeights r).comp continuous_fst).prodMk continuous_snd).continuousAt

def rawSignSpeed (w : Fin 4 → ℂ) (u v : ℂ) (k : Fin 3) :=
  fderiv ℝ ambientSigned (w,u,v) (angleVelocity k w,Type4.rootSpeed w u k,Type4.rootSpeed w v k)

theorem raw_sign_speed (r : Fin 4 → ℂ) (θ : Phase) (k : Fin 3) (x : ℝ) (u v : ℝ → ℂ)
    (hu : u x≠0)
    (du : HasDerivAt u (Type4.rootSpeed (torusWeights r (angleShift k x+θ)) (u x) k) x)
    (dv : HasDerivAt v (Type4.rootSpeed (torusWeights r (angleShift k x+θ)) (v x) k) x) :
    let w := fun t => torusWeights r (angleShift k t+θ)
    HasDerivAt (fun t => signedRoot (w t) (u t) (v t)) (rawSignSpeed (w x) (u x) (v x) k) x := by
  let w := fun t => torusWeights r (angleShift k t+θ)
  have dw : HasDerivAt w (angleVelocity k (w x)) x :=
    hasDerivAt_pi.mpr fun j => hasDerivAt_weight_angle r θ k j x
  exact (ambient_differentiable _ _ _ hu).hasFDerivAt.comp_hasDerivAt x (dw.prodMk (du.prodMk dv))

abbrev chartDelta := Connection.delta.eval chartVars

theorem delta_value (w : Fin 4 → ℂ) (u v : ℂ) (hw : e4 w=1) (hu : u≠0) (hv : v≠0)
    (hne : u≠v) (rootU : u^4=e2 w*u^2+2*e3 w*u+3) (rootV : v^4=e2 w*v^2+2*e3 w*v+3) :
    HasValue (physicalPoint w u v) chartDelta ((signedRoot w u v)^2) := by
  let q := physicalPoint w u v
  have vars (a : Axis) : HasValue q (chartVars a) (coords (q 0) (q 1) (q 2) a) := by
    cases a
    · exact param_value q 0
    · exact param_value q 1
    · exact param_value q 2
  have val := expr_value q chartVars (coords (q 0) (q 1) (q 2)) vars Connection.delta
  rw [Connection.delta_eval (coords (q 0) (q 1) (q 2))] at val
  change HasValue q chartDelta (discriminant (e1 w/u) (-3*(-(v/u)/3)) (1/u^4)) at val
  rw [show -3*(-(v/u)/3)=v/u by ring,← signedRoot_sq w u v hw hu hv hne rootU rootV] at val
  exact val

theorem signed_ne_zero (w : Fin 4 → ℂ) (u v : ℂ) (hV : Type4Chart.colorVand w≠0)
    (hu : u≠0) (hv : v≠0) : signedRoot w u v≠0 := by
  have eq := Type4Chart.vand_normalize w u hu
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (div_ne_zero hv hu)))
    (right_ne_zero_of_mul (eq ▸ hV))

end
end P10_A264947.Type211
