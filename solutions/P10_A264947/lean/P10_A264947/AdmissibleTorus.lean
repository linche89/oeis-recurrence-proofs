import P10_A264947.TorusComponents
import Mathlib.Algebra.Polynomial.Roots

/-! A finite family of nonzero Laurent polynomials in the three independent
weights admits a product torus, with positive radii, disjoint from all its zeros. -/

namespace P10_A264947.Admissible
open Finset Filter Polynomial

abbrev Exponent := Fin 3 → ℤ
abbrev Laurent3 := AddMonoidAlgebra ℂ Exponent

/-- The fourth weight is the inverse product and has already been eliminated. -/
noncomputable def value (p : Laurent3) (w : Fin 4 → ℂ) : ℂ :=
  p.coeff.sum fun e c => c * ∏ i : Fin 3, w i.castSucc ^ e i

def Avoids (r : Fin 4 → ℝ) (ps : Finset Laurent3) : Prop :=
  ∀ p ∈ ps, ∀ θ : Phase, value p (torusWeights (fun i => (r i : ℂ)) θ) ≠ 0

private def encode (B : ℕ) (e : Exponent) : ℤ :=
  e 0 + e 1 * B + e 2 * (B:ℤ)^2

private noncomputable def encodingPoly (e : Exponent) : ℤ[X] :=
  C (e 0) + C (e 1)*X + C (e 2)*X^2

private theorem encoding_injective : Function.Injective encodingPoly := by
  intro e f h
  funext i
  have he (j : ℕ) := congrArg (fun p : ℤ[X] => p.coeff j) h
  simp only [encodingPoly, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at he
  fin_cases i
  · simpa using he 0
  · simpa using he 1
  · simpa using he 2

/-- Only finitely many integer bases identify two distinct exponents in the given support. -/
private theorem choose_base (S : Finset Exponent) :
    ∃ B : ℕ, 0 < B ∧ Set.InjOn (encode B) S := by
  classical
  let bad := (S ×ˢ S).biUnion (fun pair => (encodingPoly pair.1-encodingPoly pair.2).roots.toFinset)
  let B := 1 + ∑ z ∈ bad, z.natAbs
  have good : (B:ℤ) ∉ bad := by
    intro h
    have ha := single_le_sum (fun z (_ : z ∈ bad) => Nat.zero_le z.natAbs) h
    rw [Int.natAbs_natCast] at ha
    dsimp only [B] at ha
    omega
  refine ⟨B, by dsimp [B]; omega, ?_⟩
  intro e he f hf eq
  by_contra hne
  apply good
  apply mem_biUnion.mpr
  refine ⟨(e,f), mem_product.mpr ⟨he,hf⟩, Multiset.mem_toFinset.mpr ?_⟩
  apply (Polynomial.mem_roots (sub_ne_zero.mpr (encoding_injective.ne hne))).mpr
  change (encodingPoly e - encodingPoly f).eval (B:ℤ) = 0
  simpa [encodingPoly,encode] using sub_eq_zero.mpr eq

private noncomputable def radii (B : ℕ) (T : ℝ) : Fin 4 → ℝ :=
  Fin.snoc (fun i : Fin 3 => T ^ (B^i.val)) (∏ i : Fin 3, T^(B^i.val))⁻¹

private theorem radii_pos (B : ℕ) {T : ℝ} (hT : 0<T) (i : Fin 4) : 0 < radii B T i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [radii, Fin.snoc_last]
    positivity
  · simp only [radii, Fin.snoc_castSucc]
    positivity

private theorem radii_prod (B : ℕ) {T : ℝ} (hT : 0<T) : ∏ i, radii B T i = 1 := by
  rw [Fin.prod_univ_castSucc]
  simp only [radii, Fin.snoc_castSucc, Fin.snoc_last]
  have hp : 0 < ∏ i : Fin 3, T^(B^i.val) := by positivity
  exact mul_inv_cancel₀ hp.ne'

private theorem monomial_norm (B : ℕ) {T : ℝ} (hT : 0<T) (θ : Phase) (e : Exponent) :
    ‖∏ i : Fin 3, (torusWeights (fun j => (radii B T j : ℂ)) θ i.castSucc)^e i‖ = T^encode B e := by
  have at_i (i : Fin 3) :
      ‖(torusWeights (fun j => (radii B T j : ℂ)) θ i.castSucc)^e i‖ =
        T^(((B^i.val:ℕ):ℤ)*e i) := by
    rw [norm_zpow, zpow_mul, zpow_natCast]
    simp [torusWeights,radii, Fin.snoc_castSucc, fourier_apply, Circle.norm_coe,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  rw [norm_prod]
  simp_rw [at_i]
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one,
    pow_zero, one_mul, pow_one, Nat.cast_pow, ← zpow_add₀ hT.ne']
  congr 1
  change e 0+(B:ℤ)*e 1+(B:ℤ)^2*e 2 = encode B e
  unfold encode
  ring

/-- If the encoded exponents in the support are distinct, its leading monomial
dominates the sum of the remaining monomials uniformly in all three angles. -/
private theorem eventually_nonzero (p : Laurent3) (hp : p ≠ 0) (B : ℕ)
    (hinj : Set.InjOn (encode B) p.coeff.support) :
    ∀ᶠ T : ℝ in atTop, ∀ θ : Phase, value p (torusWeights (fun j => (radii B T j:ℂ)) θ) ≠ 0 := by
  classical
  have hne : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro h; exact hp (AddMonoidAlgebra.coeff_injective (by simpa using h)))
  obtain ⟨u, hu, hmax⟩ := p.coeff.support.exists_max_image (encode B) hne
  have hu0 : 0 < ‖p.coeff u‖ := norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hu)
  let M := ∑ e ∈ p.coeff.support.erase u, ‖p.coeff e‖
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_gt_atTop (M/‖p.coeff u‖)] with T hT hM θ
  have hpos : 0 < T := by linarith
  let z := torusWeights (fun j => (radii B T j:ℂ)) θ
  let term (e : Exponent) := p.coeff e * ∏ i : Fin 3, z i.castSucc ^ e i
  have hnorm (e : Exponent) : ‖term e‖ = ‖p.coeff e‖ * T^encode B e := by
    dsimp only [term,z]
    rw [norm_mul, monomial_norm B hpos]
  have lower : ‖∑ e ∈ p.coeff.support.erase u, term e‖ ≤ M * T^(encode B u-1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro e he
    obtain ⟨hne,hee⟩ := mem_erase.mp he
    have hlt : encode B e < encode B u := lt_of_le_of_ne (hmax _ hee) (fun eq => hne (hinj hee hu eq))
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hT.le (by omega)) (norm_nonneg _)
  have strict : M*T^(encode B u-1) < ‖term u‖ := by
    have hlt := (div_lt_iff₀ hu0).mp hM
    have h := mul_lt_mul_of_pos_right hlt (zpow_pos hpos (encode B u-1))
    rw [hnorm]
    rw [zpow_sub₀ hpos.ne', zpow_one] at h ⊢
    calc
      _ < (T * ‖p.coeff u‖) * (T^encode B u / T) := h
      _ = _ := by field_simp
  intro hv
  change ∑ e ∈ p.coeff.support, term e = 0 at hv
  rw [← sum_erase_add _ _ hu] at hv
  have e : (∑ x ∈ p.coeff.support.erase u, term x) = -term u := eq_neg_of_add_eq_zero_left hv
  rw [e, norm_neg] at lower
  exact (not_lt_of_ge lower) strict

def LargeRadii (r : Fin 4 → ℝ) : Prop := ∀ i : Fin 3, 100 ≤ r i.castSucc

/-- Simultaneous nonvanishing throughout the entire torus, for arbitrary finite
nonzero Laurent polynomials with complex coefficients. -/
theorem exists_avoiding_radii_large (ps : Finset Laurent3) (hn : ∀ p ∈ ps, p ≠ 0) :
    ∃ r : Fin 4 → ℝ, LargeRadii r ∧ (∀ i, 0 < r i) ∧ ∏ i, r i = 1 ∧ Avoids r ps := by
  classical
  obtain ⟨B,hBpos,hB⟩ := choose_base (ps.biUnion (fun p => p.coeff.support))
  have ev : ∀ᶠ T : ℝ in atTop, Avoids (radii B T) ps := by
    apply ps.eventually_all.mpr
    intro p hp
    exact eventually_nonzero p (hn _ hp) B (hB.mono (fun _ h => mem_biUnion.mpr ⟨p,hp,h⟩))
  obtain ⟨T,hT,h⟩ := ((eventually_gt_atTop (100:ℝ)).and ev).exists
  have pos : 0<T := by linarith
  refine ⟨radii B T,?_,radii_pos B pos,radii_prod B pos,h⟩
  intro i
  rw [radii,Fin.snoc_castSucc]
  exact hT.le.trans (le_self_pow₀ (by linarith) (pow_ne_zero _ hBpos.ne'))

theorem exists_avoiding_radii (ps : Finset Laurent3) (hn : ∀ p ∈ ps, p ≠ 0) :
    ∃ r : Fin 4 → ℝ, (∀ i, 0 < r i) ∧ ∏ i, r i = 1 ∧ Avoids r ps := by
  obtain ⟨r,_,rest⟩ := exists_avoiding_radii_large ps hn
  exact ⟨r,rest⟩

private theorem coordinate_ne_zero {w : Fin 4 → ℂ} (hw : ∏ i, w i = 1) (i : Fin 4) : w i ≠ 0 := by
  intro hz
  have e := prod_eq_zero (mem_univ i) hz
  rw [hw] at e
  exact one_ne_zero e

private noncomputable def monomialHom (w : Fin 4 → ℂ) (hw : ∏ i, w i = 1) :
    Multiplicative Exponent →* ℂ where
  toFun e := ∏ i : Fin 3, w i.castSucc ^ e.toAdd i
  map_one' := by simp
  map_mul' a b := by
    change (∏ i : Fin 3, w i.castSucc ^ (a.toAdd i + b.toAdd i)) = _
    simp only [zpow_add₀ (coordinate_ne_zero hw _), prod_mul_distrib]

noncomputable def atWeights (w : Fin 4 → ℂ) (hw : ∏ i, w i=1) : Laurent3 →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ _ (monomialHom w hw)

theorem atWeights_apply (w : Fin 4 → ℂ) (hw : ∏ i, w i=1) (p : Laurent3) :
    atWeights w hw p = value p w := by
  rw [atWeights, AddMonoidAlgebra.lift_apply]; rfl

noncomputable def weightVariables : Fin 4 → Laurent3 :=
  Fin.snoc (fun j : Fin 3 => AddMonoidAlgebra.single (Pi.single j (1:ℤ)) 1)
    (AddMonoidAlgebra.single (fun _ => (-1:ℤ)) 1)

theorem atWeights_variable (w : Fin 4 → ℂ) (hw : ∏ i, w i=1) (j : Fin 4) :
    atWeights w hw (weightVariables j) = w j := by
  classical
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [weightVariables, Fin.snoc_last, atWeights, AddMonoidAlgebra.lift_single,
      one_smul]
    change (∏ i : Fin 3, w i.castSucc ^ (-1:ℤ)) = w (Fin.last 3)
    simp only [zpow_neg_one, prod_inv_distrib]
    have hn : (∏ i : Fin 3, w i.castSucc) ≠ 0 := prod_ne_zero_iff.mpr (fun (i : Fin 3) _ => coordinate_ne_zero hw i.castSucc)
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn, ← Fin.prod_univ_castSucc w, hw]
  · simp only [weightVariables, Fin.snoc_castSucc, atWeights, AddMonoidAlgebra.lift_single,
      one_smul]
    change (∏ i : Fin 3, w i.castSucc ^ ((Pi.single k (1:ℤ) : Fin 3 → ℤ) i)) = w k.castSucc
    rw [prod_eq_single k]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · simp

/-- The quartic discriminant considered as a Laurent polynomial in the three
independent weights. -/
noncomputable def discriminantPolynomial : Laurent3 :=
  RegularSpectrum.disc (RowSpectrum.e2 weightVariables) (RowSpectrum.e3 weightVariables)

theorem discriminant_value (w : Fin 4 → ℂ) (hw : ∏ i, w i=1) :
    value discriminantPolynomial w = RegularSpectrum.disc (RowSpectrum.e2 w) (RowSpectrum.e3 w) := by
  rw [← atWeights_apply w hw]
  simp [discriminantPolynomial, RegularSpectrum.disc, RowSpectrum.e2, RowSpectrum.e3, atWeights_variable, map_ofNat]

theorem discriminantPolynomial_ne_zero : discriminantPolynomial ≠ 0 := by
  let w := torusWeights baseRadii 0
  have hw : ∏ i, w i=1 := prod_torusWeights _ baseRadii_prod _
  have hn : RegularSpectrum.disc (RowSpectrum.e2 w) (RowSpectrum.e3 w) ≠ 0 := TorusComponents.base_regular 0
  intro h
  apply hn
  rw [← discriminant_value w hw, h]
  simp [value]

/-- Admissible positive radii can simultaneously avoid all listed Laurent divisors
and every collision of quartic roots. The actual five periods on this torus recover the count. -/
theorem exists_regular_avoiding_large (ps : Finset Laurent3) (hn : ∀ p ∈ ps, p ≠ 0) :
    ∃ r : Fin 4 → ℝ, LargeRadii r ∧ (∀ i, 0 < r i) ∧ ∏ i, r i = 1 ∧ Avoids r ps ∧
      TorusComponents.IsRegular (fun i => (r i:ℂ)) ∧
      ∀ n : ℕ, 0 < n → (a n:ℂ) = ∑ j, TorusComponents.component (fun i => (r i:ℂ)) j n := by
  classical
  obtain ⟨r,hlarge,hr,hprod,ha⟩ := exists_avoiding_radii_large (insert discriminantPolynomial ps) (by
    intro p hp; rcases mem_insert.mp hp with rfl|hp
    · exact discriminantPolynomial_ne_zero
    · exact hn _ hp)
  have hprod' : ∏ i, (r i:ℂ) = 1 := by exact_mod_cast hprod
  have hreg : TorusComponents.IsRegular (fun i => (r i:ℂ)) := by
    intro θ
    rw [← discriminant_value _ (prod_torusWeights _ hprod' θ)]
    exact ha _ (mem_insert_self ..) θ
  exact ⟨r,hlarge,hr,hprod,(fun p hp => ha p (mem_insert_of_mem hp)), hreg,
    TorusComponents.sum_components _ hprod' hreg⟩

theorem exists_regular_avoiding (ps : Finset Laurent3) (hn : ∀ p ∈ ps, p ≠ 0) :
    ∃ r : Fin 4 → ℝ, (∀ i, 0 < r i) ∧ ∏ i, r i = 1 ∧ Avoids r ps ∧
      TorusComponents.IsRegular (fun i => (r i:ℂ)) ∧
      ∀ n : ℕ, 0 < n → (a n:ℂ) = ∑ j, TorusComponents.component (fun i => (r i:ℂ)) j n := by
  obtain ⟨r,_,rest⟩ := exists_regular_avoiding_large ps hn
  exact ⟨r,rest⟩

/-- The order-41 reduction on any regular product-one torus, including those selected
to avoid the Laurent denominators of additional differential certificates. -/
theorem countRecurrence_on_regular_torus (r : Fin 4 → ℂ) (hr : ∏ i, r i=1)
    (hreg : TorusComponents.IsRegular r)
    (h4 : Actual41.SatisfiesComplex Checks.rec4 (TorusComponents.component r 0))
    (h31 : Actual41.SatisfiesComplex Actual41.compact31 (TorusComponents.component r 1))
    (h22 : Actual41.SatisfiesComplex Checks.rec22 (TorusComponents.component r 2))
    (h211 : Actual41.SatisfiesComplex Actual41.compact211 (TorusComponents.component r 3)) :
    Actual41.CountRecurrence := by
  apply Actual41.countRecurrence_of_complex_components _ _ _ _ _ ?_ h4 h31 h22 h211
    (TorusComponents.last_recurrence r hr hreg)
  intro k hk
  simpa only [Fin.sum_univ_five] using TorusComponents.sum_components r hr hreg k (by omega)

end P10_A264947.Admissible
