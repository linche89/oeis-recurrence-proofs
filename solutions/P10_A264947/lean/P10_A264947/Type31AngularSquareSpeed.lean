import P10_A264947.Type31AngularSpeeds
import P10_A264947.Type211AngularGradient

namespace P10_A264947.Type31
open Type211 (PairPoint OnPair pair_square_gradient)
open RegularSpectrum RowSpectrum QuadraticChart Type4.RationalChart Finset Filter
open scoped Topology ContDiff
noncomputable section

/-- The signed square root on two test curves with first-order contact has
the derivative forced by the archived discriminant polynomial. The actual
quartic identities are used along two genuine local branches. -/
theorem signed_speed (r : Fin 4 → ℂ) (prod : ∏ i,r i=1) (reg : TorusComponents.IsRegular r)
    (hV : ∀ θ,Type4Chart.colorVand (torusWeights r θ)≠0) (θ : Phase) (k : Fin 3)
    (x : ℝ) (u v : ℝ → ℂ) (hp : OnPair r (angleShift k x+θ,u x,v x))
    (du : HasDerivAt u (Type4.rootSpeed (torusWeights r (angleShift k x+θ)) (u x) k) x)
    (dv : HasDerivAt v (Type4.rootSpeed (torusWeights r (angleShift k x+θ)) (v x) k) x) :
    let w := fun t => torusWeights r (angleShift k t+θ)
    let q := physicalPoint (w x) (u x) (v x)
    let dq := physicalSpeeds (w x) (u x) (v x) k
    let s := fun t => signedRoot (w t) (u t) (v t)
    HasDerivAt s ((∑ j,valueAt q (parameterDeriv j chartDelta)*dq j)/(2*s x)) x := by
  let w (p : PairPoint) := torusWeights r p.1
  let q (p : PairPoint) := physicalPoint (w p) p.2.1 p.2.2
  let dq (k : Fin 3) (p : PairPoint) := physicalSpeeds (w p) p.2.1 p.2.2 k
  let s (p : PairPoint) := signedRoot (w p) p.2.1 p.2.2
  let ds (k : Fin 3) (p : PairPoint) := rawSignSpeed (w p) p.2.1 p.2.2 k
  have nz {a e f : ℂ} (h : a^4=e*a^2+2*f*a+3) : a≠0 := by rintro rfl; norm_num at h
  have H := pair_square_gradient reg q dq s ds chartDelta (by
    intro p h
    have hw : e4 (w p)=1 := by simpa only [w,e4,Fin.prod_univ_four] using prod_torusWeights r prod p.1
    exact delta_value _ _ _ hw (nz h.1) (nz h.2.1) h.2.2 h.1 h.2.1)
    (fun p h => signed_ne_zero _ _ _ (hV p.1) (nz h.1) (nz h.2.1))
    (fun j k' θ' x' b c h hb hc => point_speeds r θ' k' x' b c (nz h.1) (nz h.2.1) hb hc j)
    (fun k' θ' x' b c h hb hc => raw_sign_speed r θ' k' x' b c (nz h.1) (nz h.2.1) hb hc)
  exact H k θ x u v hp du dv

end
end P10_A264947.Type31
