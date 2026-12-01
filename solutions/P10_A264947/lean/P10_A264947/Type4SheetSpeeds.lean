import P10_A264947.RationalFrameEvaluation
import P10_A264947.RationalHermite
import P10_A264947.Type4Specialization
import P10_A264947.Type4AngularChain

/-! The rational marked parameters give the actual angle derivatives even
for a test curve which only has first-order contact with a quartic sheet. -/
namespace P10_A264947.Type4.RationalChart
open RowSpectrum Type4Chart RegularSpectrum Finset Filter Grid Hermite
open scoped Topology ContDiff

noncomputable section

abbrev RegularSheets (r : Fin 4 → ℂ) := ∀ (θ : Phase) (u : ℂ),
  let w := torusWeights r θ
  u^4 = e2 w*u^2+2*e3 w*u+3 → RegularSheet w u

private theorem weight_product (r : Fin 4 → ℂ) (hr : ∏ i,r i=1) (θ : Phase) :
    e4 (torusWeights r θ) = 1 := by simpa only [e4,Fin.prod_univ_four] using prod_torusWeights r hr θ

private theorem root_plus_color_ne (w : Fin 4 → ℂ) (u : ℂ) (hm : e4 w=1)
    (he : u^4=e2 w*u^2+2*e3 w*u+3) (h : RegularSheet w u) (j : Fin 4) : u+w j ≠ 0 := by
  have hw (i : Fin 4) : w i ≠ 0 := by
    intro hz
    have hh : ∏ i, w i = 1 := by simpa only [e4,Fin.prod_univ_four] using hm
    exact one_ne_zero (hh.symm.trans (prod_eq_zero (mem_univ i) hz))
  exact root_add_color_ne w u hw h.distinct_colors (by simpa [hm] using he) j

private abbrev weightsAlong (r : Fin 4 → ℂ) (θ : Phase) (k : Fin 3) (t : ℝ) :=
  torusWeights r (angleShift k t+θ)

private abbrev parametersAlong (w : ℝ → Fin 4 → ℂ) (z : ℝ → ℂ) (t : ℝ) :=
  sheetPoint (w t) (z t)

private abbrev chartSpeeds (w : Fin 4 → ℂ) (u : ℂ) (k : Fin 3) : Fin 3 → ℂ :=
  ![angleMatrix w u 0 k,angleMatrix w u 1 k,chartT u * angleMatrix w u 2 k]

theorem local_coefficient_branch (e f : ℝ → ℂ) (de df : ℂ) (x : ℝ) (u : ℂ)
    (he : HasDerivAt e de x) (hf : HasDerivAt f df x) (hd : disc (e x) (f x) ≠ 0)
    (hr : u^4=e x*u^2+2*f x*u+3) :
    ∃ b : ℝ → ℂ, b x=u ∧ HasDerivAt b (rootVelocity (e x) (f x) de df u) x ∧
      ∀ᶠ t in 𝓝 x, (b t)^4=e t*(b t)^2+2*f t*(b t)+3 := by
  let p (t : ℝ) := (e t,f t)
  obtain ⟨g,hg,hsm,hnear⟩ := root_branch (p x) u hr hd
  let b (t : ℝ) := g (p t)
  have hb : b x=u := hg
  have hp : DifferentiableAt ℝ p x := (he.prodMk hf).differentiableAt
  have differentiable : DifferentiableAt ℝ b x :=
    ((hsm.differentiableAt (by simp)).restrictScalars ℝ).comp x hp
  have roots : ∀ᶠ t in 𝓝 x, (b t)^4=e t*(b t)^2+2*f t*(b t)+3 :=
    hp.continuousAt.tendsto.eventually hnear
  have velocity := @branch_velocity e f b x de df he hf differentiable hd roots
  rw [hb] at velocity
  exact ⟨b,hb,velocity,roots⟩

theorem local_angular_branch (r : Fin 4 → ℂ) (reg : TorusComponents.IsRegular r)
    (θ : Phase) (k : Fin 3) (x : ℝ) (u : ℂ)
    (hr : u^4=e2 (weightsAlong r θ k x)*u^2+2*e3 (weightsAlong r θ k x)*u+3) :
    ∃ b : ℝ → ℂ, b x = u ∧ HasDerivAt b (rootSpeed (weightsAlong r θ k x) u k) x ∧
      ∀ᶠ t in 𝓝 x, (b t)^4=e2 (weightsAlong r θ k t)*(b t)^2+2*e3 (weightsAlong r θ k t)*(b t)+3 := by
  obtain ⟨_,he,hf⟩ := hasDerivAt_elementary_angle r θ k x
  exact local_coefficient_branch (fun t => e2 (weightsAlong r θ k t)) (fun t => e3 (weightsAlong r θ k t))
    (e2Velocity k (weightsAlong r θ k x)) (e3Velocity k (weightsAlong r θ k x)) x u he hf
    (reg (angleShift k x+θ)) hr

private theorem parameter_derivatives (r : Fin 4 → ℂ) (hr : ∏ i,r i=1) (θ : Phase) (k : Fin 3)
    (x : ℝ) (b : ℝ → ℂ) (hb : HasDerivAt b (rootSpeed (weightsAlong r θ k x) (b x) k) x)
    (he : (b x)^4 = e2 (weightsAlong r θ k x)*(b x)^2+2*e3 (weightsAlong r θ k x)*(b x)+3)
    (hs : RegularSheet (weightsAlong r θ k x) (b x)) (i : Fin 3) :
    HasDerivAt (fun t => parametersAlong (weightsAlong r θ k) b t i)
      (parameterSpeed (weightsAlong r θ k x) (b x) k i) x :=
  marked_along r θ k i x b hb (root_plus_color_ne _ _ (weight_product r hr _) he hs _)

private theorem physical_coordinate_speed (r : Fin 4 → ℂ) (θ : Phase) (k : Fin 3) (x : ℝ)
    (b : ℝ → ℂ) (hb : HasDerivAt b (rootSpeed (weightsAlong r θ k x) (b x) k) x)
    (h0 : b x ≠ 0) (j : Fin 3) :
    HasDerivAt (fun t => spectralCoords (weightsAlong r θ k t) (b t) (axisAt j))
      (chartSpeeds (weightsAlong r θ k x) (b x) k j) x := by
  have h := chart_along r θ k x b hb h0
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem local_coordinate_speed (r : Fin 4 → ℂ) (hr : ∏ i,r i=1) (sheets : RegularSheets r)
    (θ : Phase) (k : Fin 3) (x : ℝ) (b : ℝ → ℂ)
    (hb : HasDerivAt b (rootSpeed (weightsAlong r θ k x) (b x) k) x)
    (roots : ∀ᶠ t in 𝓝 x, (b t)^4 = e2 (weightsAlong r θ k t)*(b t)^2+2*e3 (weightsAlong r θ k t)*(b t)+3)
    (j : Fin 3) :
    HasDerivAt (fun t => valueAt (parametersAlong (weightsAlong r θ k) b t) (genericCoords (axisAt j)))
      (chartSpeeds (weightsAlong r θ k x) (b x) k j) x := by
  have h0 := (sheets (angleShift k x+θ) (b x) roots.self_of_nhds).root_ne_zero
  apply (physical_coordinate_speed r θ k x b hb h0 j).congr_of_eventuallyEq
  filter_upwards [roots] with t ht
  exact ((chart_values _ (b t) (weight_product r hr _) ht (sheets (angleShift k t+θ) (b t) ht)).1 (axisAt j)).value_eq

private theorem transfer_tangent (q p : ℝ → Fin 3 → ℂ) (x : ℝ) (dq : Fin 3 → ℂ)
    (he : p x=q x) (hq : ∀ i, HasDerivAt (fun t => q t i) (dq i) x)
    (hp : ∀ i, HasDerivAt (fun t => p t i) (dq i) x) (f : F) (v : ℂ) (hf : f ∈ regularAt (q x))
    (hd : HasDerivAt (fun t => valueAt (p t) f) v x) :
    HasDerivAt (fun t => valueAt (q t) f) v x := by
  have hf' : f ∈ regularAt (p x) := he ▸ hf
  have same := (valueAt_derivative p dq x f hf' hp).unique hd
  rw [he] at same
  exact (valueAt_derivative q dq x f hf hq).congr_deriv same

theorem sheet_coord_speeds (r : Fin 4 → ℂ) (hr : ∏ i,r i=1) (reg : TorusComponents.IsRegular r)
    (sheets : RegularSheets r) (θ : Phase) (k : Fin 3) (x : ℝ) (z : ℝ → ℂ)
    (hzroot : let w := torusWeights r (angleShift k x+θ)
      z x^4 = e2 w*z x^2 + 2*e3 w*z x + 3)
    (hz : HasDerivAt z (rootSpeed (torusWeights r (angleShift k x+θ)) (z x) k) x) :
    let w := fun t => torusWeights r (angleShift k t+θ)
    let J := angleMatrix (w x) (z x)
    (∀ i, HasDerivAt (fun t => sheetPoint (w t) (z t) i) (parameterSpeed (w x) (z x) k i) x) ∧
    (∀ j, HasDerivAt (fun t => valueAt (sheetPoint (w t) (z t)) (genericCoords (axisAt j)))
      (![J 0 k,J 1 k,chartT (z x)*J 2 k] j) x) := by
  let w := weightsAlong r θ k
  have hsheet : RegularSheet (w x) (z x) := sheets (angleShift k x+θ) (z x) hzroot
  have hq := parameter_derivatives r hr θ k x z hz hzroot hsheet
  refine ⟨hq,?_⟩
  obtain ⟨b,hb,hd,roots⟩ := local_angular_branch r reg θ k x (z x) hzroot
  have hdb : HasDerivAt b (rootSpeed (w x) (b x) k) x := hb ▸ hd
  have hqb := parameter_derivatives r hr θ k x b hdb roots.self_of_nhds
    (sheets (angleShift k x+θ) (b x) roots.self_of_nhds)
  have eqp : parametersAlong w b x = parametersAlong w z x := congrArg (sheetPoint (w x)) hb
  intro j
  have val := (chart_values (w x) (z x) (weight_product r hr _) hzroot hsheet).1 (axisAt j)
  have db := local_coordinate_speed r hr sheets θ k x b hdb roots j
  rw [hb] at db hqb
  exact transfer_tangent (parametersAlong w z) (parametersAlong w b) x _ eqp hq hqb
    (genericCoords (axisAt j)) _ ⟨_,val⟩ db

/-- Angular derivative of an arbitrary regular Hermite primitive or amplitude.
The weights are exactly the rows of the physical angular matrix. -/
theorem sheet_function_derivative (r : Fin 4 → ℂ) (hr : ∏ i,r i=1) (reg : TorusComponents.IsRegular r)
    (sheets : RegularSheets r) (θ : Phase) (k : Fin 3) (x : ℝ) (z : ℝ → ℂ)
    (hzroot : let w := torusWeights r (angleShift k x+θ)
      z x^4 = e2 w*z x^2 + 2*e3 w*z x + 3)
    (hz : HasDerivAt z (rootSpeed (torusWeights r (angleShift k x+θ)) (z x) k) x)
    (f : F) (hf : f ∈ chartAlgebra ℂ genericCoords genericRoot) :
    let w := fun t => torusWeights r (angleShift k t+θ)
    let q := fun t => sheetPoint (w t) (z t)
    let J := angleMatrix (w x) (z x)
    HasDerivAt (fun t => valueAt (q t) f) (∑ j, valueAt (q x) (logGradient f j)*J j k) x := by
  let w (t : ℝ) := torusWeights r (angleShift k t+θ)
  let q (t : ℝ) := sheetPoint (w t) (z t)
  let S := chartAlgebra ℂ genericCoords genericRoot
  have hs := sheets (angleShift k x+θ) (z x) hzroot
  have hm := weight_product r hr (angleShift k x+θ)
  have hle : S ≤ regularAt (q x) := chart_regular_at _ _ hm hzroot hs
  obtain ⟨hq,hv⟩ := sheet_coord_speeds r hr reg sheets θ k x z hzroot hz
  exact chart_curve_log_derivative q _ (fun j => angleMatrix (w x) (z x) j k) x f (chartT (z x))
    ((chart_values _ _ hm hzroot hs).1 Axis.t) (hle hf)
    (fun a => hle (coordinate_mem _ _ a)) (fun a => hle (chartAlgebra_chartDeriv a hf)) hq hv

end
end P10_A264947.Type4.RationalChart
