import P10_A264947.AdmissibleTorus
import P10_A264947.Type4Compression

/-! A Laurent divisor on the three independent weights for the actual Ore denominator S.
Its zero set is the projected root-cover pole set. Roots are taken without multiplicity:
repeated factors do not change which tori avoid the divisor. -/

namespace P10_A264947.Type4
open Finset Polynomial Admissible

/-- The polynomial parsed by the type-4 Ore compression. -/
noncomputable def denominatorPolynomial : ℂ[X] := EulerAction.val X denominator

private theorem evalHorner (cs : List ℤ) (t : ℂ) :
    (EulerAction.val (X : ℂ[X]) cs).eval t = EulerAction.val t cs := by
  induction cs with
  | nil => simp
  | cons a cs ih => simp [EulerAction.val_cons, ih]

theorem denominatorPolynomial_eval (t : ℂ) :
    denominatorPolynomial.eval t = EulerAction.val t denominator := evalHorner _ _

private theorem horner_at_zero (cs : List ℤ) : EulerAction.val (0:ℂ) cs = (cs.headD 0 : ℤ) := by
  cases cs with
  | nil => simp
  | cons a cs => simp [EulerAction.val_cons]

theorem denominatorPolynomial_ne_zero : denominatorPolynomial ≠ 0 := by
  have head : denominator.headD 0 = (-4508 : ℤ) := by
    native_decide
  intro h
  have e := denominatorPolynomial_eval 0
  rw [h, eval_zero, horner_at_zero, head] at e
  norm_num at e

/-- A finite set containing all u for which S(u⁴) or S(u⁻⁴) vanishes. -/
noncomputable def poleRoots (S : ℂ[X]) : Finset ℂ :=
  S.roots.toFinset.biUnion fun z =>
    (X^4-C z : ℂ[X]).roots.toFinset ∪ (C z*X^4-1 : ℂ[X]).roots.toFinset

private theorem direct_ne_zero (z : ℂ) : (X^4-C z : ℂ[X]) ≠ 0 := by
  intro h
  have hz := congrArg (fun p : ℂ[X] => p.coeff 4) h
  norm_num [coeff_sub, coeff_X_pow, coeff_C] at hz

private theorem inverse_ne_zero (z : ℂ) : (C z*X^4-1 : ℂ[X]) ≠ 0 := by
  intro h
  have hz := congrArg (Polynomial.eval (0:ℂ)) h
  norm_num at hz

private theorem poleRoot_direct {S : ℂ[X]} (hS : S ≠ 0) (u : ℂ) (h : S.eval (u^4)=0) :
    u ∈ poleRoots S := by
  apply mem_biUnion.mpr
  refine ⟨u^4, Multiset.mem_toFinset.mpr ((mem_roots hS).mpr h), mem_union_left _ ?_⟩
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots (direct_ne_zero _)).mpr
  simp [IsRoot]

private theorem poleRoot_inverse {S : ℂ[X]} (hS : S ≠ 0) {u : ℂ} (hu : u ≠ 0)
    (h : S.eval ((u^4)⁻¹)=0) : u ∈ poleRoots S := by
  apply mem_biUnion.mpr
  refine ⟨(u^4)⁻¹, Multiset.mem_toFinset.mpr ((mem_roots hS).mpr h), mem_union_right _ ?_⟩
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots (inverse_ne_zero _)).mpr
  simp [IsRoot, hu]

/-- The quartic evaluated at a putative pole u, with its coefficients left as Laurent
polynomials on the product-one weight torus. -/
noncomputable def rootFactor (u : ℂ) : Laurent3 :=
  let c := algebraMap ℂ Laurent3
  c u^4 - RowSpectrum.e2 weightVariables * c u^2 - 2*RowSpectrum.e3 weightVariables*c u - 3

theorem rootFactor_value (w : Fin 4 → ℂ) (hw : ∏ i,w i=1) (u : ℂ) :
    value (rootFactor u) w = u^4-RowSpectrum.e2 w*u^2-2*RowSpectrum.e3 w*u-3 := by
  rw [← atWeights_apply w hw]
  have scalar (z : ℂ) : atWeights w hw (algebraMap ℂ Laurent3 z) = z := (atWeights w hw).commutes z
  simp only [rootFactor, RowSpectrum.e2, RowSpectrum.e3, map_add, map_sub, map_mul, map_pow,
    map_ofNat, scalar, atWeights_variable]

/-- No fixed u is a quartic root at every point of the product-one torus. Two
specializations suffice: the quartic at (1,1,1,1) has roots 3 and -1, and neither
of them is a root at (2,2,2,1/8). -/
theorem rootFactor_ne_zero (u : ℂ) : rootFactor u ≠ 0 := by
  intro hz
  have hval (w : Fin 4 → ℂ) (hw : ∏ i,w i=1) :
      u^4-RowSpectrum.e2 w*u^2-2*RowSpectrum.e3 w*u-3=0 := by
    rw [← rootFactor_value w hw, hz]
    simp [value]
  have h₁ := hval (fun _ => 1) (by simp)
  norm_num [RowSpectrum.e2, RowSpectrum.e3] at h₁
  have hfactor : (u-3)*(u+1)^3=0 := by linear_combination h₁
  let w : Fin 4 → ℂ := ![2,2,2,1/8]
  have w0 : w 0=2 := rfl
  have w1 : w 1=2 := rfl
  have w2 : w 2=2 := rfl
  have w3 : w 3=1/8 := rfl
  have h₂ := hval w (by rw [Fin.prod_univ_four, w0,w1,w2,w3]; norm_num)
  rw [show RowSpectrum.e2 w = 51/4 by unfold RowSpectrum.e2; rw [w0,w1,w2,w3]; norm_num,
      show RowSpectrum.e3 w = 19/2 by unfold RowSpectrum.e3; rw [w0,w1,w2,w3]; norm_num] at h₂
  have hu : u=3 ∨ u = -1 := by
    rcases mul_eq_zero.mp hfactor with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · have hz : u+1=0 := by
        by_contra hn
        exact (pow_ne_zero 3 hn) h
      exact Or.inr (eq_neg_of_add_eq_zero_left hz)
  rcases hu with rfl|rfl <;> norm_num at h₂

/-- The product of the characteristic factors at all forbidden fourth roots and
reciprocal fourth roots, retaining each distinct u once. It has the same vanishing
condition as the corresponding resultant on product-one weight specializations. -/
noncomputable def poleDivisor (S : ℂ[X]) : Laurent3 :=
  ∏ u ∈ poleRoots S, rootFactor u

theorem poleDivisor_value (S : ℂ[X]) (w : Fin 4 → ℂ) (hw : ∏ i,w i=1) :
    value (poleDivisor S) w = ∏ u ∈ poleRoots S, value (rootFactor u) w := by
  simp only [← atWeights_apply w hw, poleDivisor, map_prod]

theorem poleDivisor_ne_zero (S : ℂ[X]) : poleDivisor S ≠ 0 := by
  classical
  let factors := (poleRoots S).image rootFactor
  obtain ⟨r,_,hprod,avoid⟩ := exists_avoiding_radii factors (by
    intro p hp
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact rootFactor_ne_zero u)
  let w := torusWeights (fun i => (r i:ℂ)) 0
  have hw : ∏ i,w i=1 := prod_torusWeights _ (by exact_mod_cast hprod) _
  have h : value (poleDivisor S) w ≠ 0 := by
    rw [poleDivisor_value S w hw]
    exact prod_ne_zero_iff.mpr (fun u hu => avoid _ (mem_image_of_mem _ hu) 0)
  intro hz
  apply h
  simp [hz, value]

/-- A nonzero value of the Laurent divisor ensures that S can be inverted at
both orientations of the fourth-power coordinate on every quartic sheet. -/
theorem poleDivisor_regular {S : ℂ[X]} (hS : S ≠ 0) {w : Fin 4 → ℂ} (hw : ∏ i,w i=1)
    (ha : value (poleDivisor S) w ≠ 0) {u : ℂ}
    (hu : u^4 = RowSpectrum.e2 w*u^2+2*RowSpectrum.e3 w*u+3) :
    S.eval (u^4) ≠ 0 ∧ S.eval ((u^4)⁻¹) ≠ 0 := by
  have hu0 : u ≠ 0 := by intro h; subst u; norm_num at hu
  have hn : u ∉ poleRoots S := by
    intro hroot
    apply ha
    rw [poleDivisor_value S w hw]
    apply prod_eq_zero hroot
    rw [rootFactor_value w hw]
    linear_combination hu
  exact ⟨fun h => hn (poleRoot_direct hS u h), fun h => hn (poleRoot_inverse hS hu0 h)⟩

/-- Product-one positive radii avoiding the actual S denominator in all four
type-4 root branches, the discriminant, and any requested additional Laurent divisors. -/
theorem exists_avoiding_compression_large (ps : Finset Laurent3) (hp : ∀ p ∈ ps, p ≠ 0) :
    ∃ r : Fin 4 → ℝ, LargeRadii r ∧ (∀ i, 0<r i) ∧ ∏ i,r i=1 ∧ Avoids r ps ∧
      TorusComponents.IsRegular (fun i => (r i:ℂ)) ∧
      (∀ (θ : Phase) (u : ℂ), let w := torusWeights (fun i => (r i:ℂ)) θ
        u^4 = RowSpectrum.e2 w*u^2+2*RowSpectrum.e3 w*u+3 →
          IsUnit (EulerAction.val (u^4) denominator) ∧ IsUnit (EulerAction.val ((u^4)⁻¹) denominator)) ∧
      ∀ n : ℕ, 0<n → (a n:ℂ) = ∑ j,TorusComponents.component (fun i => (r i:ℂ)) j n := by
  classical
  obtain ⟨r,hlarge,hr,hm,ha,hreg,hsum⟩ := exists_regular_avoiding_large (insert (poleDivisor denominatorPolynomial) ps) (by
    intro p h; rcases mem_insert.mp h with rfl|h
    · exact poleDivisor_ne_zero _
    · exact hp _ h)
  refine ⟨r, hlarge, hr, hm, (fun p h => ha p (mem_insert_of_mem h)), hreg, ?_, hsum⟩
  intro θ u w hu
  have hw := prod_torusWeights (fun i => (r i:ℂ)) (by exact_mod_cast hm) θ
  have hn := poleDivisor_regular denominatorPolynomial_ne_zero hw
    (ha _ (mem_insert_self ..) θ) hu
  rw [denominatorPolynomial_eval, denominatorPolynomial_eval] at hn
  exact ⟨isUnit_iff_ne_zero.mpr hn.1,isUnit_iff_ne_zero.mpr hn.2⟩

theorem exists_avoiding_compression (ps : Finset Laurent3) (hp : ∀ p ∈ ps, p ≠ 0) :
    ∃ r : Fin 4 → ℝ, (∀ i, 0<r i) ∧ ∏ i,r i=1 ∧ Avoids r ps ∧
      TorusComponents.IsRegular (fun i => (r i:ℂ)) ∧
      (∀ (θ : Phase) (u : ℂ), let w := torusWeights (fun i => (r i:ℂ)) θ
        u^4 = RowSpectrum.e2 w*u^2+2*RowSpectrum.e3 w*u+3 →
          IsUnit (EulerAction.val (u^4) denominator) ∧ IsUnit (EulerAction.val ((u^4)⁻¹) denominator)) ∧
      ∀ n : ℕ, 0<n → (a n:ℂ) = ∑ j,TorusComponents.component (fun i => (r i:ℂ)) j n := by
  obtain ⟨r,_,rest⟩ := exists_avoiding_compression_large ps hp
  exact ⟨r,rest⟩

end P10_A264947.Type4
