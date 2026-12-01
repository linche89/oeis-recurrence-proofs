import P10_A264947.Type22GeneralPullback

/-! The original spectral component as the actual angular pullback of its traced Mellin period. -/
namespace P10_A264947.Type22Chart
open RowSpectrum RegularSpectrum TorusComponents Finset MeasureTheory
noncomputable section

def pulledTerm (w : Fin 4 → ℂ) (n : ℕ) (s p : ℂ) :=
  formNumerator (Xc (e1 w) s) (Yc s p) (Tc p)/(Type4Chart.colorVand w/p^3) *
    angularDensity w s p * (Tc p)⁻¹^n

private lemma turn_ne : turn ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

private theorem six_pulled (w l : Fin 4 → ℂ) (n : ℕ)
    (weight : ∀ i j : Fin 4, i<j →
      let s := l i+l j
      let p := l i*l j
      amp (Xc (e1 w) s) (Yc s p) (Tc p)^2*turn^3 =
        (1/8:ℂ)*(formNumerator (Xc (e1 w) s) (Yc s p) (Tc p)/(Type4Chart.colorVand w/p^3))*
          angularDensity w s p) :
    6*pairTrace l (fun s p => amp (Xc (e1 w) s) (Yc s p) (Tc p)^2*(Tc p)⁻¹^(n+1)) =
      (6/(8*turn^3))*pairTrace l (pulledTerm w (n+1)) := by
  have eq : pairTrace l (fun s p => amp (Xc (e1 w) s) (Yc s p) (Tc p)^2*(Tc p)⁻¹^(n+1))*(8*turn^3) =
      pairTrace l (pulledTerm w (n+1)) := by
    unfold pairTrace
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    split_ifs with hij
    · let s := l i+l j
      let p := l i*l j
      have hw := weight i j hij
      change amp (Xc (e1 w) s) (Yc s p) (Tc p)^2 * turn^3 = _ at hw
      change amp (Xc (e1 w) s) (Yc s p) (Tc p)^2*(Tc p)⁻¹^(n+1)*(8*turn^3) =
        formNumerator (Xc (e1 w) s) (Yc s p) (Tc p)/(Type4Chart.colorVand w/p^3) *
          angularDensity w s p * (Tc p)⁻¹^(n+1)
      linear_combination 8*((Tc p)⁻¹^(n+1))*hw
    · simp
  rw [← eq]
  field_simp [turn_ne]

theorem parts_pulled (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, (l i)^4=e2 w*(l i)^2+2*e3 w*l i+3)
    (hprod : e4 w=1) (hdisc : disc (e2 w) (e3 w)≠0)
    (hvand : Type4Chart.colorVand w≠0) (hg : PairGap (e2 w) (e3 w)) (n : ℕ) :
    parts w n 2=(6/(8*turn^3))*pairTrace l (pulledTerm w (n+1)) := by
  have hf : e3 w≠0 := by
    intro hf
    unfold PairGap at hg
    rw [hf,norm_zero] at hg
    linarith [norm_nonneg (e2 w)]
  rw [parts_pair_expansion w l hl (by intro i;rw [hprod,mul_one];exact hr i) hprod hdisc hf]
  exact six_pulled w l n (fun i j h => pair_weight_pullback_of_gap w hdisc hvand hg (hl.ne h.ne) (hr i) (hr j))

theorem baseTrace_pulled (θ : Phase) (n : ℕ) :
    baseTrace θ n = (6/(8*turn^3))*pairTrace (baseRoots θ) (pulledTerm (torusWeights baseRadii θ) (n+1)) := by
  let w := torusWeights baseRadii θ
  have hr := Classical.choose_spec (exists_simple_roots (e2 w) (e3 w) (base_regular θ))
  have hn : e4 w=1 := by
    simpa only [e4,Fin.prod_univ_four] using prod_torusWeights baseRadii baseRadii_prod θ
  rw [← baseTrace_eq]
  exact parts_pulled w _ hr.1 hr.2 hn (base_regular θ) (base_vand_ne θ) (base_pairGap θ) n

/-- The exact Haar comparison on any common admissible torus. Any ordering
of the four simple roots works; it need not be continuous. -/
theorem component_angular_mellin_at (r : Fin 4 → ℂ) (hprod : ∏ i,r i=1) (hreg : TorusComponents.IsRegular r)
    (hvand : ∀ θ, Type4Chart.colorVand (torusWeights r θ)≠0)
    (hg : ∀ θ, PairGap (e2 (torusWeights r θ)) (e3 (torusWeights r θ)))
    (l : Phase → Fin 4 → ℂ) (hl : ∀ θ,Function.Injective (l θ))
    (hr : ∀ θ i, (l θ i)^4=e2 (torusWeights r θ)*(l θ i)^2+2*e3 (torusWeights r θ)*l θ i+3)
    (n : ℕ) :
    component r 2 (n+1) = (1/(32*turn^3)) *
      ∫ θ : Phase, pairTrace (l θ) (pulledTerm (torusWeights r θ) (n+1)) ∂torusMeasure := by
  have hs (θ : Phase) := parts_pulled (torusWeights r θ) (l θ) (hl θ) (hr θ)
    (by simpa only [e4,Fin.prod_univ_four] using prod_torusWeights r hprod θ) (hreg θ) (hvand θ) (hg θ) n
  change (1/24:ℂ)*(∫ θ : Phase, parts (torusWeights r θ) n 2 ∂torusMeasure)=_
  simp_rw [hs]
  rw [integral_const_mul]
  field_simp [turn_ne]
  ring

/-- Full constants in the type-22 spectral component for every positive
row length. The integration is on the original normalized Haar torus. -/
theorem component_angular_mellin (n : ℕ) :
    component baseRadii 2 (n+1) = (1/(32*turn^3)) *
      ∫ θ : Phase, pairTrace (baseRoots θ) (pulledTerm (torusWeights baseRadii θ) (n+1)) ∂torusMeasure := by
  rw [component_mellin_integral]
  simp_rw [baseTrace_pulled]
  rw [integral_const_mul]
  field_simp [turn_ne]
  ring

end
end P10_A264947.Type22Chart
