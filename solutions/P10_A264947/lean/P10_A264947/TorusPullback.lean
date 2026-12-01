import P10_A264947.TorusStokes
import P10_A264947.Mellin

/-! Integration of exact differentials after pullback to angular coordinates.
Closed one-forms include a logarithmic differential, whose primitive need
only exist locally.
-/
namespace P10_A264947.TorusCalculus
open MeasureTheory Finset

abbrev CVec := Fin 3 → ℂ
abbrev Coeffs := Fin 3 → Phase → ℂ

def HasGradient (f : Phase → ℂ) (g : Coeffs) :=
  ∀ i θ s, HasDerivAt (fun u : ℝ => f (angleShift i u + θ)) (g i (angleShift i s + θ)) s

structure ClosedForm where
  val : Coeffs
  partialDeriv : Fin 3 → Coeffs
  continuous_val : ∀ i, Continuous (val i)
  continuous_partial : ∀ i j, Continuous (partialDeriv i j)
  gradient : ∀ i, HasGradient (val i) (partialDeriv i)
  symmetry : ∀ i j θ, partialDeriv i j θ = partialDeriv j i θ

attribute [local fun_prop] ClosedForm.continuous_val ClosedForm.continuous_partial

def mixed (a b c : CVec) : ℂ :=
  a 0*(b 1*c 2-b 2*c 1)+a 1*(b 2*c 0-b 0*c 2)+a 2*(b 0*c 1-b 1*c 0)

private def curlCoeff (f : Phase → ℂ) (b c : ClosedForm) (i j : Fin 3) (θ : Phase) :=
  f θ*(b.val i θ*c.val j θ-b.val j θ*c.val i θ)

private def curlDeriv (f : Phase → ℂ) (g : Coeffs) (b c : ClosedForm)
    (k i j : Fin 3) (θ : Phase) :=
  g k θ*(b.val i θ*c.val j θ-b.val j θ*c.val i θ) +
    f θ*((b.partialDeriv i k θ*c.val j θ+b.val i θ*c.partialDeriv j k θ) -
      (b.partialDeriv j k θ*c.val i θ+b.val j θ*c.partialDeriv i k θ))

private theorem derivative_of_curl {f : Phase → ℂ} {g : Coeffs} (hg : HasGradient f g)
    (b c : ClosedForm) (k i j θ s) :
    HasDerivAt (fun u : ℝ => curlCoeff f b c i j (angleShift k u+θ))
      (curlDeriv f g b c k i j (angleShift k s+θ)) s :=
  (hg k θ s).mul (((b.gradient i k θ s).mul (c.gradient j k θ s)).sub
    ((b.gradient j k θ s).mul (c.gradient i k θ s)))

/-- The pullback of df∧b∧c has zero integral when b and c are closed. -/
theorem exact_wedge (f : Phase → ℂ) (g : Coeffs) (b c : ClosedForm)
    (hf : Continuous f) (hc : ∀ i, Continuous (g i)) (hg : HasGradient f g) :
    (∫ θ, mixed (fun i => g i θ) (fun i => b.val i θ) (fun i => c.val i θ) ∂torusMeasure) = 0 := by
  let left : Fin 3 → Fin 3 := ![1,2,0]
  let right : Fin 3 → Fin 3 := ![2,0,1]
  let terms k := curlDeriv f g b c k (left k) (right k)
  have eq (θ : Phase) : mixed (fun i => g i θ) (fun i => b.val i θ) (fun i => c.val i θ) =
      ∑ k, terms k θ := by
    simp only [terms, curlDeriv, mixed, Fin.sum_univ_succ, Fin.sum_univ_zero]
    dsimp [left,right]
    rw [b.symmetry 1 0, b.symmetry 2 0, b.symmetry 2 1,
      c.symmetry 1 0, c.symmetry 2 0, c.symmetry 2 1]
    ring
  simp_rw [eq]
  apply integral_exact_three_form (fun k => curlCoeff f b c (left k) (right k)) terms
  · intro k
    change Continuous (fun θ => curlDeriv f g b c k (left k) (right k) θ)
    unfold curlDeriv
    fun_prop (disch := first | apply hf | apply hc | apply ClosedForm.continuous_val | apply ClosedForm.continuous_partial)
  · exact fun k θ s => derivative_of_curl hg b c k (left k) (right k) θ s

/-- The angular coefficient of dx∧dy∧dt/t. -/
def density (b : Fin 3 → ClosedForm) (θ : Phase) : ℂ :=
  mixed (fun i => (b 0).val i θ) (fun i => (b 1).val i θ) (fun i => (b 2).val i θ)

private lemma continuous_density (b : Fin 3 → ClosedForm) : Continuous (density b) := by
  unfold density mixed
  dsimp only
  fun_prop (disch := apply ClosedForm.continuous_val)

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- If the three angle derivatives obey the chain rule in closed coordinates
dx, dy, dt/t, then the corresponding integration functional annihilates all
three coordinate derivatives. -/
theorem chart_annihilates (b : Fin 3 → ClosedForm) (ev : A →ₐ[ℂ] (Phase → ℂ))
    (D : Fin 3 → Derivation ℂ A A) (hc : ∀ f, Continuous (ev f))
    (hd : ∀ f, HasGradient (ev f) (fun i θ =>
      ∑ j, ev (D j f) θ * (b j).val i θ)) (j : Fin 3) (f : A) :
    (∫ θ, ev (D j f) θ * density b θ ∂torusMeasure) = 0 := by
  let g i θ := ∑ j, ev (D j f) θ * (b j).val i θ
  have hgc i : Continuous (g i) := by
    dsimp [g]; fun_prop (disch := first | apply hc | apply ClosedForm.continuous_val)
  let l : Fin 3 → Fin 3 := ![1,2,0]
  let r : Fin 3 → Fin 3 := ![2,0,1]
  have eq (θ : Phase) : ev (D j f) θ*density b θ =
      mixed (fun i => g i θ) (fun i => (b (l j)).val i θ) (fun i => (b (r j)).val i θ) := by
    fin_cases j <;> simp [g,density,mixed,l,r, Fin.sum_univ_succ] <;> ring
  simp_rw [eq]
  exact exact_wedge _ g _ _ (hc f) hgc (hd f)

/-- The Haar integral weighted by the pulled-back logarithmic volume form
is a closed Mellin period whenever evaluation obeys the angular chain rule. -/
noncomputable def closedPeriod (b : Fin 3 → ClosedForm) (ev : A →ₐ[ℂ] (Phase → ℂ))
    (D : Fin 3 → Derivation ℂ A A) (t : Aˣ)
    (hx : D 0 (t:A) = 0) (hy : D 1 (t:A) = 0) (ht : D 2 (t:A) = (t:A))
    (hc : ∀ f, Continuous (ev f))
    (hd : ∀ f, HasGradient (ev f) (fun i θ => ∑ j, ev (D j f) θ * (b j).val i θ)) :
    Mellin.ClosedPeriod ℂ A where
  t := t
  dx := D 0
  dy := D 1
  theta := D 2
  dx_t := hx
  dy_t := hy
  theta_t := ht
  integrate := {
    toFun := fun f => ∫ θ, ev f θ * density b θ ∂torusMeasure
    map_add' := by
      intro f g
      simp only [map_add, Pi.add_apply, add_mul]
      apply integral_add <;> apply Continuous.integrable_of_hasCompactSupport
        <;> first | exact (hc _).mul (continuous_density b) | exact HasCompactSupport.of_compactSpace _
    map_smul' := by
      intro r f
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, integral_const_mul] }
  stokes_x := chart_annihilates b ev D hc hd 0
  stokes_y := chart_annihilates b ev D hc hd 1
  stokes_theta := chart_annihilates b ev D hc hd 2

end P10_A264947.TorusCalculus
