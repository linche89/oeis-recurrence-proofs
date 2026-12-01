import P10_A264947.Type22Local
import P10_A264947.TorusDerivatives

/-! Angular derivatives on all six sheets of the type-22 torus pullback. -/
namespace P10_A264947.Type22Chart
open RowSpectrum RegularSpectrum TorusComponents Filter
open scoped Topology
noncomputable section

def pairVelocity (e f a b p : ℂ) :=
  (8*f*p^3*b-p*(p^2+3)^2*a)/pairPartial e f p

def sumVelocity (f b p c : ℂ) :=
  -2*b*p/(p^2+3)+2*f*(p^2-3)*c/(p^2+3)^2

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruct the derivative of u+v from that of p=uv, without choosing an
ordering within a pair. -/
theorem sum_tangent (f p s : ℝ → ℂ) (z : ℝ) (b c : ℂ)
    (hf : HasDerivAt f b z) (hp : HasDerivAt p c z) (hn : p z^2+3≠0)
    (hs : ∀ᶠ t in 𝓝 z, s t= -2*f t*p t/(p t^2+3)) :
    HasDerivAt s (sumVelocity (f z) b (p z) c) z := by
  have d := (((hf.const_mul (-2)).mul hp).div ((hp.pow 2).add_const 3) hn)
  have deq : HasDerivAt (fun t => -2*f t*p t/(p t^2+3)) (sumVelocity (f z) b (p z) c) z := by
    apply d.congr_deriv
    simp only [Pi.mul_apply,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one]
    unfold sumVelocity
    field_simp [hn]
    ring
  exact deq.congr_of_eventuallyEq hs

/-- A point of the actual six-element fiber, represented symmetrically. -/
def IsBasePair (θ : Phase) (s p : ℂ) : Prop :=
  ∃ u v : ℂ, u≠v ∧ u^4=(baseEF θ).1*u^2+2*(baseEF θ).2*u+3 ∧
    v^4=(baseEF θ).1*v^2+2*(baseEF θ).2*v+3 ∧ s=u+v ∧ p=u*v

/-- Regular coordinates, the signed square root, and the archived common
Hermite denominator on each actual sheet. -/
theorem IsBasePair.regular {θ : Phase} {s p : ℂ} (h : IsBasePair θ s p) :
    let x := Xc (e1 (torusWeights baseRadii θ)) s
    let y := Yc s p
    let t := Tc p
    s≠0 ∧ p≠0 ∧ delta x y t≠0 ∧ hermiteDenominator y t≠0 := by
  obtain ⟨u,v,hn,hu,hv,rfl,rfl⟩ := h
  have hs : u+v ≠ 0 := by
    intro h
    have hh := (pair_coordinates hn hu hv).2
    have : (baseEF θ).2=0 := by simpa only [chartF,h,neg_zero,zero_mul,zero_div] using hh
    exact base_third_ne θ this
  have nz {x : ℂ} (hx : x^4=(baseEF θ).1*x^2+2*(baseEF θ).2*x+3) : x≠0 := by
    rintro rfl
    norm_num at hx
  exact ⟨hs,mul_ne_zero (nz hu) (nz hv),base_delta_ne θ hn hu hv,base_hermite_ne θ hn hu hv⟩

set_option backward.isDefEq.respectTransparency false in
/-- Derivatives of X=A/s, y=s²/p, and t=p⁻² along an angular line. The
last coordinate records the coefficient of the logarithmic form dt/t. -/
theorem angular_coordinates (θ : Phase) (k : Fin 3) (z : ℝ)
    (s p : ℝ → ℂ) (ds dp : ℂ) (sheet : IsBasePair (angleShift k z+θ) (s z) (p z))
    (hs : HasDerivAt s ds z) (hp : HasDerivAt p dp z) :
    let a := fun t => e1 (torusWeights baseRadii (angleShift k t+θ))
    let da := e1Velocity k (torusWeights baseRadii (angleShift k z+θ))
    HasDerivAt (fun t => Xc (a t) (s t)) ((da*s z-a z*ds)/s z^2) z ∧
      HasDerivAt (fun t => Yc (s t) (p t)) (2*s z/p z*ds-(s z)^2/(p z)^2*dp) z ∧
      HasDerivAt (fun t => Tc (p t)) (Tc (p z)*(-2/p z)*dp) z := by
  obtain ⟨hn1,hn2,_,_⟩ := sheet.regular
  exact ⟨(hasDerivAt_elementary_angle baseRadii θ k z).1.div hs hn1,
    mellin_tangent s p z ds dp hs hp hn2⟩

/-- Angular differentiation of any actual type-22 pair trace. The premise is a
one-sheet chain rule with specified coordinate velocities on a regular sheet. -/
theorem angle_pairTrace (θ : Phase) (k : Fin 3) (z : ℝ) (G : ℝ → ℂ → ℂ → ℂ) (D : ℂ → ℂ → ℂ)
    (hd : ∀ (s p : ℝ → ℂ), IsBasePair (angleShift k z+θ) (s z) (p z) →
      let w := torusWeights baseRadii (angleShift k z+θ)
      let dp := pairVelocity (e2 w) (e3 w) (e2Velocity k w) (e3Velocity k w) (p z)
      HasDerivAt s (sumVelocity (e3 w) (e3Velocity k w) (p z) dp) z →
      HasDerivAt p dp z → HasDerivAt (fun t => G t (s t) (p t)) (D (s z) (p z)) z) :
    HasDerivAt (fun t => pairTrace (baseRoots (angleShift k t+θ)) (G t))
      (pairTrace (baseRoots (angleShift k z+θ)) D) z := by
  let η := fun t => angleShift k t+θ
  let w := fun t => torusWeights baseRadii (η t)
  let e := fun t => e2 (w t)
  let f := fun t => e3 (w t)
  have hη : Continuous η := continuous_angle_path θ k
  obtain ⟨l,hl,hr,ht⟩ := local_pair_trace (η z)
  obtain ⟨_,he,hf⟩ := hasDerivAt_elementary_angle baseRadii θ k z
  apply hasDerivAt_pairTrace η z hη.continuousAt (fun i v => l i (baseEF v)) ht G D
  intro i j hij
  let u := fun t => l i (baseEF (η t))
  let v := fun t => l j (baseEF (η t))
  let s := fun t => u t+v t
  let p := fun t => u t*v t
  have h := hr.self_of_nhds
  have good : IsBasePair (η z) (s z) (p z) :=
    ⟨u z,v z,h.1.ne hij.ne,h.2 i,h.2 j,rfl,rfl⟩
  let dp := pairVelocity (e z) (f z) (e2Velocity k (w z)) (e3Velocity k (w z)) (p z)
  have dprod : HasDerivAt p dp z :=
    local_pair_velocity (η z) l hl hr i j hij.ne e f z _ _ he hf rfl
  have hnon : p z^2+3 ≠ 0 := (product_resolvent (base_third_ne (η z)) (h.1.ne hij.ne) (h.2 i) (h.2 j)).1
  have heq : ∀ᶠ t in 𝓝 z, s t= -2*f t*p t/(p t^2+3) := by
    have htend : Tendsto (fun t => baseEF (η t)) (𝓝 z) (𝓝 (baseEF (η z))) :=
      (continuous_baseEF.comp hη).continuousAt
    filter_upwards [htend.eventually hr] with t ht'
    exact (product_resolvent (base_third_ne (η t)) (ht'.1.ne hij.ne) (ht'.2 i) (ht'.2 j)).2.1
  exact hd s p good (sum_tangent f p s z _ dp hf dprod hnon heq) dprod

end
end P10_A264947.Type22Chart
