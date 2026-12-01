import P10_A264947.Type211AngularForms
import P10_A264947.Type4SheetSpeeds

namespace P10_A264947.Type211
open RowSpectrum RegularSpectrum Type4.RationalChart Filter Finset
open scoped Topology ContDiff

/-- Transfer a signed square-root velocity from two genuine local branches to
arbitrary test curves with the same first-order contact at the marked pair. -/
theorem pair_square_gradient {r : Fin 4 → ℂ} (reg : TorusComponents.IsRegular r)
    (q : PairPoint → Fin 3 → ℂ) (dq : Fin 3 → PairPoint → Fin 3 → ℂ)
    (s : PairValue) (ds : Fin 3 → PairValue) (δ : F)
    (hsquare : ∀ p, OnPair r p → HasValue (q p) δ ((s p)^2))
    (hnz : ∀ p, OnPair r p → s p ≠ 0)
    (hq : ∀ j, PairGradient r (fun p => q p j) (fun k p => dq k p j))
    (hs : PairGradient r s ds) :
    PairGradient r s (fun k p => (∑ j,valueAt (q p) (parameterDeriv j δ)*dq k p j)/(2*s p)) := by
  intro k θ x u v
  dsimp only
  intro hp du dv
  let η (t : ℝ) := angleShift k t+θ
  let w (t : ℝ) := torusWeights r (η t)
  obtain ⟨b,bu,db,rootB⟩ := local_angular_branch r reg θ k x (u x) hp.1
  obtain ⟨c,cv,dc,rootC⟩ := local_angular_branch r reg θ k x (v x) hp.2.1
  have db' : HasDerivAt b (Type4.rootSpeed (w x) (b x) k) x := by simpa only [bu] using db
  have dc' : HasDerivAt c (Type4.rootSpeed (w x) (c x) k) x := by simpa only [cv] using dc
  have ne : b x≠c x := by simpa only [bu,cv] using hp.2.2
  have near : ∀ᶠ t in 𝓝 x,b t≠c t := (db.continuousAt.ne_iff_eventually_ne dc.continuousAt).mp ne
  let p (t : ℝ) : PairPoint := (η t,b t,c t)
  have on : ∀ᶠ t in 𝓝 x,OnPair r (p t) := by
    filter_upwards [rootB,rootC,near] with t hb hc hne
    exact ⟨hb,hc,hne⟩
  have sq : (fun t => valueAt (q (p t)) δ) =ᶠ[𝓝 x] (fun t => (s (p t))^2) :=
    on.mono fun t ht => (hsquare _ ht).value_eq
  have hr := hsquare _ on.self_of_nhds
  have dval := valueAt_derivative (fun t => q (p t)) (dq k (p x)) x δ
    (show δ∈regularAt (q (p x)) from ⟨_,hr⟩)
    (fun j => hq j k θ x b c on.self_of_nhds db' dc')
  have dbs := hs k θ x b c on.self_of_nhds db' dc'
  have dsq : HasDerivAt (fun t => valueAt (q (p t)) δ) (2*s (p x)*ds k (p x)) x := by
    have hh := (dbs.fun_pow 2).congr_of_eventuallyEq sq
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using hh
  have same := dsq.unique dval
  dsimp only [p,η] at same
  rw [bu,cv] at same
  apply (hs k θ x u v hp du dv).congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) (hnz _ hp))).mpr
  linear_combination same

end P10_A264947.Type211
