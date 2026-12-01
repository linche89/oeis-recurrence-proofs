import P10_A264947.Type31AngularForms
import P10_A264947.Type31SpectralPair
import P10_A264947.Type211AngularSpeeds
import P10_A264947.Type211AngularGradient

namespace P10_A264947.Type31
open RowSpectrum RegularSpectrum QuadraticChart Type4.RationalChart Grid Finset
open Type211 (PairPoint OnPair angleMatrix31 angleMatrix31_column pair_square_gradient)
noncomputable section

def physicalPoint (w : Fin 4 → ℂ) (u v : ℂ) : Fin 3 → ℂ := ![e1 w/u,v/u,1/(u^3*v)]
def physicalSpeeds (w : Fin 4 → ℂ) (u v : ℂ) (k : Fin 3) : Fin 3 → ℂ :=
  ![angleMatrix31 w u v 0 k,angleMatrix31 w u v 1 k,physicalPoint w u v 2*angleMatrix31 w u v 2 k]

theorem point_continuous (r : Fin 4 → ℂ) (p : PairPoint) (hu : p.2.1≠0) (hv : p.2.2≠0) :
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
  · exact V.div U hu
  · exact continuousAt_const.div ((U.pow 3).mul V) (mul_ne_zero (pow_ne_zero _ hu) hv)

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
  let M := Type211.angleMatrix (w x) (u x) (v x)
  let J := angleMatrix31 (w x) (u x) (v x)
  have col := angleMatrix31_column (w x) (u x) (v x) k
  have h0 : J 0 k=M 0 k := congrFun col 0
  have h1 : J 1 k=(v x/u x)*M 2 k := congrFun col 1
  have h2 : J 2 k=M 1 k/(1/(u x)^4)-M 2 k := congrFun col 2
  change ∀ j, HasDerivAt (fun t => physicalPoint (w t) (u t) (v t) j) (physicalSpeeds (w x) (u x) (v x) k j) x
  intro j
  fin_cases j
  · change HasDerivAt (fun t => e1 (w t)/u t) (J 0 k) x
    rw [h0]
    exact Type211.point_speeds r θ k x u v hu hv du dv 0
  · change HasDerivAt (fun t => v t/u t) (J 1 k) x
    rw [h1]
    apply (dv.div du hu).congr_deriv
    change (V*u x-v x*U)/(u x)^2=(v x/u x)*((V-(v x/u x)*U)/((v x/u x)*u x))
    field_simp [hu,hv] <;> ring
  · change HasDerivAt (fun t => 1/((u t)^3*v t)) ((1/((u x)^3*v x))*J 2 k) x
    rw [h2]
    apply ((hasDerivAt_const x (1:ℂ)).div ((du.fun_pow 3).mul dv) (mul_ne_zero (pow_ne_zero _ hu) hv)).congr_deriv
    change (0*((u x)^3*v x)-1*(((3:ℂ)*(u x)^2*U)*(v x)+(u x)^3*V))/((u x)^3*v x)^2 =
      (1/((u x)^3*v x))*((-4*(1/(u x)^4)*U/u x)/(1/(u x)^4)-(V-(v x/u x)*U)/((v x/u x)*u x))
    field_simp [hu,hv] <;> ring

def signedRoot (w : Fin 4 → ℂ) (u v : ℂ) := Type211.signedRoot w u v/(v/u)^3

theorem signedRoot_eq (w : Fin 4 → ℂ) (u v : ℂ) (hu : u≠0) (hv : v≠0) :
    signedRoot w u v=4*Type4Chart.colorVand (fun j => w j/u) := by
  unfold signedRoot Type211.signedRoot
  field_simp [div_ne_zero hv hu]

theorem sign_continuous (r : Fin 4 → ℂ) (p : PairPoint) (hu : p.2.1≠0) (hv : p.2.2≠0) :
    ContinuousAt (fun y : PairPoint => signedRoot (torusWeights r y.1) y.2.1 y.2.2) p := by
  have U : ContinuousAt (fun y : PairPoint => y.2.1) p := (continuous_fst.comp continuous_snd).continuousAt
  have V : ContinuousAt (fun y : PairPoint => y.2.2) p := (continuous_snd.comp continuous_snd).continuousAt
  exact (Type211.sign_continuous r p hu).div ((V.div U hu).pow 3) (pow_ne_zero _ (div_ne_zero hv hu))

def rawSignSpeed (w : Fin 4 → ℂ) (u v : ℂ) (k : Fin 3) :=
  let R := v/u
  let R' := (Type4.rootSpeed w v k*u-v*Type4.rootSpeed w u k)/u^2
  (Type211.rawSignSpeed w u v k*R^3-Type211.signedRoot w u v*(3*R^2*R'))/(R^3)^2

theorem raw_sign_speed (r : Fin 4 → ℂ) (θ : Phase) (k : Fin 3) (x : ℝ) (u v : ℝ → ℂ)
    (hu : u x≠0) (hv : v x≠0)
    (du : HasDerivAt u (Type4.rootSpeed (torusWeights r (angleShift k x+θ)) (u x) k) x)
    (dv : HasDerivAt v (Type4.rootSpeed (torusWeights r (angleShift k x+θ)) (v x) k) x) :
    let w := fun t => torusWeights r (angleShift k t+θ)
    HasDerivAt (fun t => signedRoot (w t) (u t) (v t)) (rawSignSpeed (w x) (u x) (v x) k) x := by
  let hs := Type211.raw_sign_speed r θ k x u v hu du dv
  exact hs.div ((dv.div du hu).fun_pow 3) (pow_ne_zero _ (div_ne_zero hv hu))

abbrev chartDelta := model.delta.eval chartVars

theorem delta_value (w : Fin 4 → ℂ) (u v : ℂ) (hw : e4 w=1) (hu : u≠0) (hv : v≠0)
    (hne : u≠v) (rootU : u^4=e2 w*u^2+2*e3 w*u+3) (rootV : v^4=e2 w*v^2+2*e3 w*v+3) :
    HasValue (physicalPoint w u v) chartDelta ((signedRoot w u v)^2) := by
  let q := physicalPoint w u v
  have vars (a : Axis) : HasValue q (chartVars a) (coords (q 0) (q 1) (q 2) a) := by
    cases a
    · exact param_value q 0
    · exact param_value q 1
    · exact param_value q 2
  have val := expr_value q chartVars (coords (q 0) (q 1) (q 2)) vars model.delta
  rw [disc_spec (coords (q 0) (q 1) (q 2))] at val
  change HasValue q chartDelta (16*discriminant (coordinates (e1 w) u v)) at val
  rw [← signed_discriminant w hne rootU rootV hw] at val
  rw [signedRoot_eq w u v hu hv]
  convert val using 1 <;> ring

theorem signed_ne_zero (w : Fin 4 → ℂ) (u v : ℂ) (hV : Type4Chart.colorVand w≠0)
    (hu : u≠0) (hv : v≠0) : signedRoot w u v≠0 :=
  div_ne_zero (Type211.signed_ne_zero w u v hV hu hv) (pow_ne_zero _ (div_ne_zero hv hu))

end
end P10_A264947.Type31
