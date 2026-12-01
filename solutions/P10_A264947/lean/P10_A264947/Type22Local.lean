import P10_A264947.Type22Chart
import P10_A264947.LocalRoots

/-! Local derivatives of the six type-22 spectral pair products. -/

namespace P10_A264947.Type22Chart
open RowSpectrum RegularSpectrum TorusComponents Finset Filter
open scoped Topology ContDiff
noncomputable section

/-- Partial derivative of the actual pair resolvent with respect to its last variable. -/
def pairPartial (e f p : ℂ) : ℂ :=
  (2*p+e)*(p^2+3)^2 + (p^2+e*p-3)*4*p*(p^2+3)-12*f^2*p^2

theorem pairPartial_chart (s p : ℂ) (hp : p ≠ 0) :
    pairPartial (chartE s p) (chartF s p) p = p^3*(p^2+3)*H (Yc s p) (Tc p) := by
  unfold pairPartial chartE chartF Yc Tc H
  field_simp [hp]
  ring

/-- Every actual pair product is a simple root of the sextic. Its local implicit
coordinate thus has the stated nonzero denominator along the entire torus. -/
theorem base_pairPartial_ne (θ : Phase) {u v : ℂ} (hn : u ≠ v)
    (hu : u^4=e2 (torusWeights baseRadii θ)*u^2+2*e3 (torusWeights baseRadii θ)*u+3)
    (hv : v^4=e2 (torusWeights baseRadii θ)*v^2+2*e3 (torusWeights baseRadii θ)*v+3) :
    pairPartial (e2 (torusWeights baseRadii θ)) (e3 (torusWeights baseRadii θ)) (u*v) ≠ 0 := by
  obtain ⟨he,hf⟩ := pair_coordinates hn hu hv
  have hp : u*v ≠ 0 := by
    rcases eq_or_ne u 0 with eq|un
    · simp [eq] at hu
    rcases eq_or_ne v 0 with eq|vn
    · simp [eq] at hv
    exact mul_ne_zero un vn
  have h1 := (product_resolvent (base_third_ne θ) hn hu hv).1
  have h2 := (base_pair_regular θ hn hu hv).2.2.2.1
  rw [he,hf,pairPartial_chart _ _ hp]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) h1) h2

set_option backward.isDefEq.respectTransparency false in
/-- Total derivative of the sextic with variable complex coefficients along a real curve. -/
theorem pairPolynomial_tangent (e f p : ℝ → ℂ) (z : ℝ) (a b c : ℂ)
    (he : HasDerivAt e a z) (hf : HasDerivAt f b z) (hp : HasDerivAt p c z) :
    HasDerivAt (fun v => pairPolynomial (e v) (f v) (p v))
      (p z*(p z^2+3)^2*a - 8*f z*p z^3*b + pairPartial (e z) (f z) (p z)*c) z := by
  have dA := (((hp.fun_pow 2).add (he.mul hp)).sub (hasDerivAt_const z (3:ℂ)))
  have dB := (((hp.fun_pow 2).add (hasDerivAt_const z (3:ℂ))).fun_pow 2)
  have dC := (((hf.fun_pow 2).const_mul 4).mul (hp.fun_pow 3))
  have d := (dA.mul dB).sub dC
  simp only [Pi.add_def, Pi.sub_def, Pi.mul_def, Nat.reduceSub, Nat.cast_ofNat, pow_one] at d
  apply d.congr_deriv
  unfold pairPartial
  ring

/-- The derivative of a local pair product is independent of the analytic root ordering. -/
theorem branch_tangent (e f p : ℝ → ℂ) (z : ℝ) (a b c : ℂ)
    (he : HasDerivAt e a z) (hf : HasDerivAt f b z) (hp : HasDerivAt p c z)
    (hzero : ∀ᶠ v in 𝓝 z, pairPolynomial (e v) (f v) (p v)=0)
    (hn : pairPartial (e z) (f z) (p z) ≠ 0) :
    HasDerivAt p ((8*f z*p z^3*b-p z*(p z^2+3)^2*a)/pairPartial (e z) (f z) (p z)) z := by
  have d := pairPolynomial_tangent e f p z a b c he hf hp
  have eq0 : (fun v => pairPolynomial (e v) (f v) (p v)) =ᶠ[𝓝 z] (fun _ => 0) := hzero
  have d0 : HasDerivAt (fun _ : ℝ => (0:ℂ)) _ z := d.congr_of_eventuallyEq eq0.symm
  have eq := d0.unique (hasDerivAt_const z (0:ℂ))
  apply hp.congr_deriv
  apply (eq_div_iff hn).2
  linear_combination eq

/-- A trace over the six unordered pairs, acting on a function of their sum and product. -/
def pairTrace (l : Fin 4 → ℂ) (F : ℂ → ℂ → ℂ) : ℂ :=
  ∑ i, ∑ j, if i<j then F (l i+l j) (l i*l j) else 0

theorem twice_pairTrace (l : Fin 4 → ℂ) (F : ℂ → ℂ → ℂ) :
    2*pairTrace l F = ∑ i : Fin 4, ∑ j : Fin 4,
      if i=j then 0 else F (l i+l j) (l i*l j) := by
  simp +decide [pairTrace,Fin.sum_univ_four,add_comm,mul_comm]
  ring

/-- Permutations of the four roots preserve the six-sheet trace, also for
the coefficients of pulled-back differential forms. -/
theorem pairTrace_perm (l : Fin 4 → ℂ) (F : ℂ → ℂ → ℂ) (σ : Equiv.Perm (Fin 4)) :
    pairTrace (l ∘ σ) F = pairTrace l F := by
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [twice_pairTrace,twice_pairTrace]
  let g (i j : Fin 4) := if i=j then (0:ℂ) else F (l i+l j) (l i*l j)
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, g (σ i) (σ j) := by simp [g]
    _ = ∑ i : Fin 4, ∑ j : Fin 4, g (σ i) j := by
      apply sum_congr rfl
      intro i _
      exact Equiv.sum_comp σ (g (σ i))
    _ = _ := Equiv.sum_comp σ (fun i => ∑ j, g i j)

private lemma root_relabel (w l m : Fin 4 → ℂ) (hl : Function.Injective l) (hm : Function.Injective m)
    (hr : ∀ i, (l i)^4 = e2 w*(l i)^2+2*e3 w*l i+3*e4 w)
    (hs : ∀ i, (m i)^4 = e2 w*(m i)^2+2*e3 w*m i+3*e4 w) :
    ∃ σ : Equiv.Perm (Fin 4), l=m ∘ σ := by
  have someIndex (i : Fin 4) : ∃ j, l i=m j := by
    have h := congrArg (Polynomial.eval (l i)) (root_poly w m hm hs)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h
    rw [hr i,sub_self] at h
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp h.symm
    exact ⟨j,sub_eq_zero.mp hj⟩
  choose σ hσ using someIndex
  have hi : Function.Injective σ := fun i j h => hl ((hσ i).trans ((congrArg m h).trans (hσ j).symm))
  exact ⟨Equiv.ofBijective σ ⟨hi,Finite.surjective_of_injective hi⟩,funext hσ⟩

def baseEF (θ : Phase) : ℂ × ℂ := (e2 (torusWeights baseRadii θ), e3 (torusWeights baseRadii θ))

theorem continuous_baseEF : Continuous baseEF := by
  unfold baseEF e2 e3
  have h := continuous_torusWeights baseRadii
  fun_prop

/-- In a neighborhood of every point of the actual integration torus, any six-pair
trace agrees with the same sum on four smooth local roots. This covers primitives
as well as the counting integrand, without differentiating an arbitrary root ordering. -/
theorem local_pair_trace (θ : Phase) :
    ∃ l : Fin 4 → (ℂ × ℂ) → ℂ, (∀ i, ContDiffAt ℂ ⊤ (l i) (baseEF θ)) ∧
      (∀ᶠ q in 𝓝 (baseEF θ), Function.Injective (fun i => l i q) ∧
        ∀ i, (l i q)^4=q.1*(l i q)^2+2*q.2*(l i q)+3) ∧
      ∀ᶠ η in 𝓝 θ, ∀ F : ℂ → ℂ → ℂ,
        pairTrace (baseRoots η) F = pairTrace (fun i => l i (baseEF η)) F := by
  obtain ⟨l,hl,hr⟩ := local_roots (baseEF θ) (base_regular θ)
  refine ⟨l,hl,hr,?_⟩
  filter_upwards [(continuous_baseEF.continuousAt (x:=θ)).tendsto.eventually hr] with η hη
  let w := torusWeights baseRadii η
  have hb := Classical.choose_spec (exists_simple_roots (e2 w) (e3 w) (base_regular η))
  have hn : e4 w=1 := by
    simpa only [e4,Fin.prod_univ_four] using prod_torusWeights baseRadii baseRadii_prod η
  have ⟨σ,hs⟩ := root_relabel w (baseRoots η) (fun i => l i (baseEF η)) hb.1 hη.1
    (by intro i; rw [hn,mul_one]; exact hb.2 i) (by intro i; rw [hn,mul_one]; exact hη.2 i)
  intro F
  rw [hs]
  exact pairTrace_perm _ _ σ

/-- Explicit velocity of each local pair along any differentiable curve of
coefficients through the integration torus. -/
theorem local_pair_velocity (θ : Phase) (l : Fin 4 → (ℂ × ℂ) → ℂ)
    (hl : ∀ i, ContDiffAt ℂ ⊤ (l i) (baseEF θ))
    (hr : ∀ᶠ q in 𝓝 (baseEF θ), Function.Injective (fun i => l i q) ∧
        ∀ i, (l i q)^4=q.1*(l i q)^2+2*q.2*(l i q)+3)
    (i j : Fin 4) (hij : i ≠ j) (e f : ℝ → ℂ) (z : ℝ) (a b : ℂ)
    (he : HasDerivAt e a z) (hf : HasDerivAt f b z) (hz : (e z,f z)=baseEF θ) :
    let p := fun t => l i (e t,f t)*l j (e t,f t)
    HasDerivAt p ((8*f z*p z^3*b-p z*(p z^2+3)^2*a)/pairPartial (e z) (f z) (p z)) z := by
  let g := fun t => (e t,f t)
  let p := fun t => l i (g t)*l j (g t)
  have dg : DifferentiableAt ℝ g z := he.differentiableAt.prodMk hf.differentiableAt
  have lift (k : Fin 4) : DifferentiableAt ℝ (fun t => l k (g t)) z := by
    have hk := ((hl k).differentiableAt (by simp)).restrictScalars ℝ
    rw [← hz] at hk
    exact hk.comp z dg
  have dp : DifferentiableAt ℝ p z := (lift i).mul (lift j)
  have cont : Tendsto g (𝓝 z) (𝓝 (baseEF θ)) := hz ▸ dg.continuousAt
  have hn : f z ≠ 0 := by rw [show f z=(baseEF θ).2 from congrArg Prod.snd hz]; exact base_third_ne θ
  have hzero : ∀ᶠ t in 𝓝 z, pairPolynomial (e t) (f t) (p t) = 0 := by
    filter_upwards [cont.eventually hr,hf.continuousAt.eventually_ne hn] with t ht ht'
    exact (product_resolvent ht' (ht.1.ne hij) (ht.2 i) (ht.2 j)).2.2
  have simple : pairPartial (e z) (f z) (p z) ≠ 0 := by
    have h := hr.self_of_nhds
    have eqE : e z=(baseEF θ).1 := congrArg Prod.fst hz
    have eqF : f z=(baseEF θ).2 := congrArg Prod.snd hz
    dsimp only [p,g]
    rw [hz,eqE,eqF]
    exact base_pairPartial_ne θ (h.1.ne hij) (h.2 i) (h.2 j)
  exact branch_tangent e f p z a b _ he hf dp.hasDerivAt hzero simple

theorem baseTrace_eq_pairTrace (θ : Phase) (n : ℕ) :
    baseTrace θ n = 6*pairTrace (baseRoots θ) (fun s p =>
      amp (Xc (e1 (torusWeights baseRadii θ)) s) (Yc s p) (Tc p)^2*(Tc p)⁻¹^(n+1)) := rfl

/-- The angular derivative of a global trace equals the trace of the six local
derivatives. Both sides use the arbitrary fixed root labeling at the end, while
only the locally smooth branches are differentiated. -/
theorem hasDerivAt_pairTrace (η : ℝ → Phase) (z : ℝ) (hη : ContinuousAt η z)
    (l : Fin 4 → Phase → ℂ)
    (htrace : ∀ᶠ θ in 𝓝 (η z), ∀ F : ℂ → ℂ → ℂ,
      pairTrace (baseRoots θ) F = pairTrace (fun i => l i θ) F)
    (G : ℝ → ℂ → ℂ → ℂ) (D : ℂ → ℂ → ℂ)
    (hd : ∀ i j : Fin 4, i<j → HasDerivAt
      (fun t => G t (l i (η t)+l j (η t)) (l i (η t)*l j (η t)))
      (D (l i (η z)+l j (η z)) (l i (η z)*l j (η z))) z) :
    HasDerivAt (fun t => pairTrace (baseRoots (η t)) (G t)) (pairTrace (baseRoots (η z)) D) z := by
  rw [htrace.self_of_nhds D]
  have ds : HasDerivAt (fun t => pairTrace (fun i => l i (η t)) (G t))
      (pairTrace (fun i => l i (η z)) D) z := by
    unfold pairTrace
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    by_cases h : i<j
    · simpa only [if_pos h] using hd i j h
    · simpa only [if_neg h] using (hasDerivAt_const z (0:ℂ))
  apply ds.congr_of_eventuallyEq
  filter_upwards [hη.tendsto.eventually htrace] with t ht
  exact ht (G t)

/-- Continuity of the finite trace follows locally on the actual base torus. -/
theorem continuousAt_pairTrace (θ : Phase) (l : Fin 4 → Phase → ℂ)
    (htrace : ∀ᶠ η in 𝓝 θ, ∀ F : ℂ → ℂ → ℂ,
      pairTrace (baseRoots η) F = pairTrace (fun i => l i η) F)
    (G : Phase → ℂ → ℂ → ℂ) (hc : ∀ i j : Fin 4, i<j → ContinuousAt
      (fun η => G η (l i η+l j η) (l i η*l j η)) θ) :
    ContinuousAt (fun η => pairTrace (baseRoots η) (G η)) θ := by
  have cont : ContinuousAt (fun η => pairTrace (fun i => l i η) (G η)) θ := by
    unfold pairTrace
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    by_cases h : i<j
    · simpa only [if_pos h] using (hc i j h).tendsto
    · simpa only [if_neg h] using (tendsto_const_nhds : Tendsto (fun _ : Phase => (0:ℂ)) (𝓝 θ) (𝓝 0))
  apply cont.congr
  filter_upwards [htrace] with η hη
  exact (hη (G η)).symm

end
end P10_A264947.Type22Chart
