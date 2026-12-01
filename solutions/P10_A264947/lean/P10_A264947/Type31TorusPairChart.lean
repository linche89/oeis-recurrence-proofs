import P10_A264947.QuadraticChartPairData
import P10_A264947.Type31AngularSquareSpeed

namespace P10_A264947.Type31
open RowSpectrum RegularSpectrum QuadraticChart Type4.RationalChart Finset
open Type211 (PairPoint OnPair formMatrix)
noncomputable section

private def actualPoint (r : Fin 4 → ℂ) (p : PairPoint) := physicalPoint (torusWeights r p.1) p.2.1 p.2.2
private def actualRoot (r : Fin 4 → ℂ) (p : PairPoint) := signedRoot (torusWeights r p.1) p.2.1 p.2.2

private theorem speeds_eq {r : Fin 4 → ℂ} (reg : TorusComponents.IsRegular r) (p : PairPoint)
    (hp : OnPair r p) (k : Fin 3) : pairSpeeds (angularForms reg) (actualPoint r) p k =
        physicalSpeeds (torusWeights r p.1) p.2.1 p.2.2 k := by
  have M := angularForms_matrix reg p hp
  change formMatrix (angularForms reg) p = _ at M
  unfold pairSpeeds physicalSpeeds
  rw [M] <;> rfl

/-- The actual spectral torus supplies every geometric and differential input
of the quadratic regular-function model. -/
def actualPairChart (r : Fin 4 → ℂ) (prod : ∏ i,r i=1) (reg : TorusComponents.IsRegular r)
    (hV : ∀ θ, Type4Chart.colorVand (torusWeights r θ)≠0) : PairChart r chartDelta (angularForms reg) := by
  have nz {u e f : ℂ} (h : u^4=e*u^2+2*f*u+3) : u≠0 := by rintro rfl; norm_num at h
  exact {
    point := actualPoint r
    root := actualRoot r
    discr := fun p hp => delta_value _ _ _ (by simpa only [e4,Fin.prod_univ_four] using prod_torusWeights r prod p.1)
      (nz hp.1) (nz hp.2.1) hp.2.2 hp.1 hp.2.1
    root_ne := fun p hp => signed_ne_zero _ _ _ (hV p.1) (nz hp.1) (nz hp.2.1)
    point_cont := fun p hp => point_continuous r p (nz hp.1) (nz hp.2.1)
    root_cont := fun p hp => sign_continuous r p (nz hp.1) (nz hp.2.1)
    point_grad := fun j k θ x u v hp du dv => by
      let p : PairPoint := (angleShift k x+θ,u x,v x)
      change HasDerivAt _ (pairSpeeds (angularForms reg) (actualPoint r) p k j) x
      rw [speeds_eq reg p hp]
      exact point_speeds r θ k x u v (nz hp.1) (nz hp.2.1) du dv j
    root_grad := fun k θ x u v hp du dv => by
      let p : PairPoint := (angleShift k x+θ,u x,v x)
      change HasDerivAt _ ((∑ j,valueAt (actualPoint r p) (parameterDeriv j chartDelta) *
        pairSpeeds (angularForms reg) (actualPoint r) p k j)/(2*actualRoot r p)) x
      rw [speeds_eq reg p hp]
      exact signed_speed r prod reg hV θ k x u v hp du dv }

theorem actualPairChart_point (r prod reg hV p) :
    (actualPairChart r prod reg hV).point p = physicalPoint (torusWeights r p.1) p.2.1 p.2.2 := rfl

theorem actualPairChart_root (r prod reg hV p) :
    (actualPairChart r prod reg hV).root p = signedRoot (torusWeights r p.1) p.2.1 p.2.2 := rfl

theorem actualPairChart_root_div_four (r prod reg hV) (p : PairPoint) (hp : OnPair r p) :
    (actualPairChart r prod reg hV).root p/4 = Type4Chart.colorVand (fun i => torusWeights r p.1 i/p.2.1) := by
  have nz {u e f : ℂ} (h : u^4=e*u^2+2*f*u+3) : u≠0 := by rintro rfl; norm_num at h
  rw [actualPairChart_root,signedRoot_eq _ _ _ (nz hp.1) (nz hp.2.1)]
  ring

end
end P10_A264947.Type31
