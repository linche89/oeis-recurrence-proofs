import P10_A264947.Type22PhysicalForms
import P10_A264947.Type22Pullback
import P10_A264947.Type4SheetSpeeds

namespace P10_A264947.Type22.Physical
open RegularSpectrum RowSpectrum TracePullback Type211 Type22Chart Type4.RationalChart Filter Matrix Finset
open scoped Topology
noncomputable section
variable {r : Fin 4 → ℂ}

private theorem partial_ne (T : Torus r) (p : PairPoint) (hp : OnPair r p) :
    pairPartial (e2 (torusWeights r p.1)) (e3 (torusWeights r p.1)) (p.2.1*p.2.2) ≠ 0 := by
  let w := torusWeights r p.1
  have hc := pair_coordinates hp.2.2 hp.1 hp.2.1
  change e2 w = Type22Chart.chartE (p.2.1+p.2.2) (p.2.1*p.2.2) ∧
    e3 w = Type22Chart.chartF (p.2.1+p.2.2) (p.2.1*p.2.2) at hc
  have Hn := (nonzero_factors T p hp).2
  have q := (product_resolvent (third_ne T p.1) hp.2.2 hp.1 hp.2.1).1
  change pairPartial (e2 w) (e3 w) (p.2.1*p.2.2) ≠ 0
  rw [hc.1,hc.2,pairPartial_chart _ _ (product_ne p hp)]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (product_ne p hp)) q) Hn

/-- On each actual pair the symmetric sextic velocities and the two marked
quartic root velocities induce the same first derivatives of the sum and product. -/
theorem sheet_velocities_along (T : Torus r) (θ : Phase) (k : Fin 3) (x : ℝ) (u v : ℂ)
    (hp : OnPair r (angleShift k x+θ,u,v)) :
    let w := torusWeights r (angleShift k x+θ)
    productDerivative w (u*v) k = Type4.rootSpeed w u k*v+u*Type4.rootSpeed w v k ∧
    sumDerivative w (u*v) k = Type4.rootSpeed w u k+Type4.rootSpeed w v k := by
  let η (t : ℝ) := angleShift k t+θ
  let w (t : ℝ) := torusWeights r (η t)
  let e (t : ℝ) := e2 (w t)
  let f (t : ℝ) := e3 (w t)
  obtain ⟨b,bu,db,rb⟩ := local_angular_branch r T.regular θ k x u hp.1
  obtain ⟨c,cv,dc,rc⟩ := local_angular_branch r T.regular θ k x v hp.2.1
  let prod (t : ℝ) := b t*c t
  let sum (t : ℝ) := b t+c t
  have near : ∀ᶠ t in 𝓝 x, b t ≠ c t :=
    (db.continuousAt.ne_iff_eventually_ne dc.continuousAt).mp (by rw [bu,cv]; exact hp.2.2)
  have both : ∀ᶠ t in 𝓝 x,
      sum t = -2*f t*prod t/((prod t)^2+3) ∧ pairPolynomial (e t) (f t) (prod t)=0 := by
    filter_upwards [rb,rc,near] with t hu hv huv
    exact (product_resolvent (third_ne T (η t)) huv hu hv).2
  have P := db.mul dc
  have S := db.add dc
  obtain ⟨_,de,df⟩ := hasDerivAt_elementary_angle r θ k x
  have px : prod x=u*v := by simp [prod,bu,cv]
  have dp : HasDerivAt prod (productDerivative (w x) (u*v) k) x := by
    have nz := partial_ne T (angleShift k x+θ,u,v) hp
    have actual := branch_tangent e f prod x _ _ _ de df P (both.mono fun _ h => h.2)
      (by simpa only [px] using nz)
    simpa only [px,productDerivative,pairVelocity,e,f] using actual
  have ds : HasDerivAt sum (sumDerivative (w x) (u*v) k) x := by
    have nz := (product_resolvent (third_ne T (η x)) hp.2.2 hp.1 hp.2.1).1
    have actual := sum_tangent f prod sum x _ _ df dp (by simpa only [px] using nz) (both.mono fun _ h => h.1)
    simpa only [px,sumDerivative,f] using actual
  exact ⟨by simpa only [bu,cv] using dp.unique P,ds.unique S⟩

theorem sheet_velocities (T : Torus r) (p : PairPoint) (hp : OnPair r p) (k : Fin 3) :
    let w := torusWeights r p.1
    productDerivative w (p.2.1*p.2.2) k=Type4.rootSpeed w p.2.1 k*p.2.2+p.2.1*Type4.rootSpeed w p.2.2 k ∧
    sumDerivative w (p.2.1*p.2.2) k=Type4.rootSpeed w p.2.1 k+Type4.rootSpeed w p.2.2 k := by
  have zero : angleShift k 0 + p.1 = p.1 := by
    have hz : angleShift k 0=0 := by funext i; simp [angleShift]
    rw [hz,zero_add]
  have hh : OnPair r (angleShift k 0+p.1,p.2.1,p.2.2) := by simpa only [zero] using hp
  simpa only [zero] using sheet_velocities_along T p.1 k 0 p.2.1 p.2.2 hh

end
end P10_A264947.Type22.Physical
