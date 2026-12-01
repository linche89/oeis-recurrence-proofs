import P10_A264947.Type4HermiteResultant
import P10_A264947.Type4HermiteInitial

/-! Joint regularity of the archived type-4 Hermite forms on every quartic sheet. -/

namespace P10_A264947.Type4
open Grid Finset Polynomial Admissible RowSpectrum

/-- Initial primitive, seven reduced forms, six other primitives, and the common
denominator used in the terminal relation. The expressions come from the archive. -/
def hermiteDenominators : List Expr :=
  [Hermite.initialPrimitive.den] ++ (List.ofFn (fun i : Fin 7 => (Hermite.reduced i.val).den)) ++
    (List.ofFn (fun i : Fin 6 => (Hermite.primitive i.val).den)) ++ [Hermite.finalDen]

private def tOnly : Expr → Bool
  | .const _ => true
  | .var i => decide (i = Axis.t)
  | .add a b | .mul a b => tOnly a && tOnly b
  | .neg a | .pow a _ => tOnly a

/-- All fifteen archived denominators depend only on t and survive t=2. -/
private theorem denominator_check :
    hermiteDenominators.all (fun e => tOnly e.tidy && decide (e.eval (coords (0:ℤ) 0 2) ≠ 0)) = true := by
  native_decide

private theorem eval_at_t (e : Expr) {R : Type*} [CommRing R] (v : Axis → R) (h : tOnly e=true) :
    e.eval v = e.eval (coords 0 0 (v .t)) := by
  induction e with
  | const => rfl
  | var i => cases i <;> simp_all [tOnly,Expr.eval,coords]
  | add p q hp hq =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg₂ (·+·) (hp h1) (hq h2)
  | mul p q hp hq =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg₂ (·*·) (hp h1) (hq h2)
  | neg p hp => exact congrArg Neg.neg (hp h)
  | pow p n hp => exact congrArg (fun z => z^n) (hp h)

private noncomputable def tPolynomial (e : Expr) : ℂ[X] := e.eval (coords 0 0 X)

private theorem polynomial_value (e : Expr) (he : e ∈ hermiteDenominators) (v : Axis → ℂ) :
    (tPolynomial e).eval (v .t) = e.eval v := by
  have ht := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp denominator_check _ he)).1
  have h := Expr.map_eval (evalRingHom (v .t)) (coords (0:ℂ[X]) 0 X) e
  change (tPolynomial e).eval (v .t) = _ at h
  have hv : (fun a => evalRingHom (v .t) (coords (0:ℂ[X]) 0 X a)) = coords 0 0 (v .t) := by
    funext a; cases a <;> simp [coords]
  rw [hv] at h
  exact h.trans (by simpa only [Expr.eval_tidy] using (eval_at_t e.tidy v ht).symm)

private theorem tPolynomial_ne_zero (e : Expr) (he : e ∈ hermiteDenominators) : tPolynomial e ≠ 0 := by
  have hz := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp denominator_check _ he)).2
  have hcast := Expr.map_eval (Int.castRingHom ℂ) (coords (0:ℤ) 0 2) e
  have hv : (fun i => Int.castRingHom ℂ (coords (0:ℤ) 0 2 i)) = coords (0:ℂ) 0 2 := by
    funext i; cases i <;> norm_num [coords]
  rw [hv] at hcast
  have hc : e.eval (coords (0:ℂ) 0 2) ≠ 0 := by
    rw [← hcast]; change ((e.eval (coords (0:ℤ) 0 2) : ℤ):ℂ) ≠ 0; exact_mod_cast hz
  intro h
  apply hc
  rw [← polynomial_value e he, h,Polynomial.eval_zero]

/-- Each of the four original y- or t-dependent connection factors is used
exactly as in the archived expressions. -/
private theorem hermitePole_eval (x y t : ℂ) :
    Hermite.poleProduct.eval (coords x y t) = hermitePoleProduct y t := by
  exact Hermite.poleProduct_eval _

structure HermiteDomain (v : Axis → ℂ) : Prop where
  parameter : v .t ≠ 0
  compression : IsUnit (EulerAction.val (v .t) denominator)
  pole : Hermite.poleProduct.eval v ≠ 0
  amplitude : amplitudeDenominator (v .y) (v .t) ≠ 0
  initial : Hermite.initialPrimitive.den.eval v ≠ 0
  reduced : ∀ k : Fin 7, (Hermite.reduced k.val).den.eval v ≠ 0
  primitive : ∀ k : Fin 6, (Hermite.primitive k.val).den.eval v ≠ 0
  terminal : Hermite.finalDen.eval v ≠ 0

/-- The connection denominators are nonzero whenever the projected pole and
the parameter are nonzero. This uses the checked scale identity for each row. -/
theorem HermiteDomain.connection {v : Axis → ℂ} (h : HermiteDomain v) (a : Fin 2) (i : Fin 3) :
    (connection a i).denominator.eval v ≠ 0 := by
  have hscale : (Hermite.commonScale a).eval v ≠ 0 := by
    by_cases ha : a=0 <;> simp [Hermite.commonScale,ha,h.parameter,Hermite.eval_expr_nat v 1,Hermite.eval_expr_nat v 2]
  intro hz
  have H := Hermite.connection_scale v a i
  rw [hz,mul_zero] at H
  exact (mul_ne_zero hscale h.pole) H.symm

/-- One torus avoids the discriminant, the actual S(t), G(y,t), the fourteen
form denominators and the additional terminal denominator on every quartic sheet. -/
theorem exists_hermite_domain_large (ps : Finset Laurent3) (hp : ∀ p∈ps, p ≠ 0) :
    ∃ r : Fin 4 → ℝ, LargeRadii r ∧ (∀ i, 0<r i) ∧ ∏ i,r i=1 ∧ Avoids r ps ∧
      TorusComponents.IsRegular (fun i => (r i:ℂ)) ∧
      (∀ (θ : Phase) (u : ℂ), let w := torusWeights (fun i => (r i:ℂ)) θ
        u^4=e2 w*u^2+2*e3 w*u+3 → ∀ x : ℂ, HermiteDomain (coords x (e3 w/u^3) ((u^4)⁻¹))) ∧
      ∀ n : ℕ, 0<n → (a n:ℂ) = ∑ j,TorusComponents.component (fun i => (r i:ℂ)) j n := by
  classical
  let factors := (hermiteDenominators.map (fun e => poleDivisor (tPolynomial e))).toFinset
  obtain ⟨r,hlarge,hr,hprod,ha,hreg,hs,hsum⟩ := exists_avoiding_compression_large (ps ∪ insert hermiteResultant factors) (by
    intro p hp'
    rcases mem_union.mp hp' with h|h
    · exact hp _ h
    · rcases mem_insert.mp h with rfl|h
      · exact hermiteResultant_ne_zero
      · obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact poleDivisor_ne_zero _)
  refine ⟨r,hlarge,hr,hprod,(fun p h => ha p (mem_union_left _ h)),hreg,?_,hsum⟩
  intro θ u w hu x
  have hw : ∏ i,w i=1 := prod_torusWeights (fun i => (r i:ℂ)) (by exact_mod_cast hprod) θ
  have hG := hermiteG_on_root hw (ha _ (mem_union_right _ (mem_insert_self ..)) θ) hu
  have hu0 : u ≠ 0 := by intro h; subst u; norm_num at hu
  have den (e : Expr) (he : e ∈ hermiteDenominators) :
      e.eval (coords x (e3 w/u^3) ((u^4)⁻¹)) ≠ 0 := by
    rw [← polynomial_value e he]
    apply (poleDivisor_regular (tPolynomial_ne_zero e he) hw ?_ hu).2
    exact ha _ (mem_union_right _ (mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)))) θ
  refine ⟨inv_ne_zero (pow_ne_zero 4 hu0), (hs θ u hu).2, (by rw [hermitePole_eval]; exact hG), ?_,
    den _ (by simp [hermiteDenominators]), ?_, ?_, den _ (by simp [hermiteDenominators])⟩
  · change amplitudeDenominator (e3 w/u^3) ((u^4)⁻¹) ≠ 0
    intro hz
    apply hG
    unfold amplitudeDenominator at hz
    have he : e3 w/u^3 + 3*(u^4)⁻¹+1 = 0 := by linear_combination hz/2
    unfold hermitePoleProduct
    rw [he]
    ring
  · intro k
    apply den
    simp only [hermiteDenominators,List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_ofFn.mpr ⟨k,rfl⟩)))
  · intro k
    apply den
    simp only [hermiteDenominators,List.mem_append]
    exact Or.inl (Or.inr (List.mem_ofFn.mpr ⟨k,rfl⟩))

theorem exists_hermite_domain (ps : Finset Laurent3) (hp : ∀ p∈ps, p ≠ 0) :
    ∃ r : Fin 4 → ℝ, (∀ i, 0<r i) ∧ ∏ i,r i=1 ∧ Avoids r ps ∧
      TorusComponents.IsRegular (fun i => (r i:ℂ)) ∧
      (∀ (θ : Phase) (u : ℂ), let w := torusWeights (fun i => (r i:ℂ)) θ
        u^4=e2 w*u^2+2*e3 w*u+3 → ∀ x : ℂ, HermiteDomain (coords x (e3 w/u^3) ((u^4)⁻¹))) ∧
      ∀ n : ℕ, 0<n → (a n:ℂ) = ∑ j,TorusComponents.component (fun i => (r i:ℂ)) j n := by
  obtain ⟨r,_,rest⟩ := exists_hermite_domain_large ps hp
  exact ⟨r,rest⟩

end P10_A264947.Type4
