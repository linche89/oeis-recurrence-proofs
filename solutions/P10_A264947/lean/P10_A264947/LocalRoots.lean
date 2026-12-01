import P10_A264947.SimpleRoots
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Local smooth branches of the spectral quartic. The four branches share a
neighborhood and remain distinct there. -/
namespace P10_A264947.RegularSpectrum
open Filter
open scoped Topology ContDiff

private def equation (w : (ℂ × ℂ) × ℂ) : ℂ :=
  w.2^4 - w.1.1*w.2^2 - 2*w.1.2*w.2 - 3

theorem root_branch (p : ℂ × ℂ) (u : ℂ)
    (hr : u^4 = p.1*u^2+2*p.2*u+3) (hd : disc p.1 p.2 ≠ 0) :
    ∃ b : (ℂ × ℂ) → ℂ, b p = u ∧ ContDiffAt ℂ ⊤ b p ∧
      ∀ᶠ q in 𝓝 p, (b q)^4 = q.1*(b q)^2 + 2*q.2*b q + 3 := by
  let k := 4*u^3 - 2*p.1*u - 2*p.2
  have hk : k ≠ 0 := by
    intro h
    apply hd
    have hz := bezout_root p.1 p.2 u hr
    change bez _ _ _ * k = _ at hz
    simpa only [h, mul_zero] using hz.symm
  have hsm : ContDiffAt ℂ ⊤ equation (p,u) := by unfold equation; fun_prop
  have hdv : HasDerivAt (fun z : ℂ => equation (p,z)) k u := by
    convert! (((((hasDerivAt_id u).pow 4).sub (((hasDerivAt_id u).pow 2).const_mul p.1)).sub
      ((hasDerivAt_id u).const_mul (2*p.2))).sub_const 3) using 1 <;> simp [equation,k] <;> ring
  have hp := (hsm.differentiableAt (by simp)).hasFDerivAt.comp u
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) p u)
  have inv : (fderiv ℂ equation (p,u) ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 k hk), ?_⟩
    exact (hdv.hasFDerivAt_equiv hk).unique hp
  let b := hsm.implicitFunction (by simp) inv
  refine ⟨b, hsm.implicitFunction_apply_self _ inv, hsm.contDiffAt_implicitFunction _ inv, ?_⟩
  filter_upwards [hsm.eventually_apply_implicitFunction (by simp) inv] with q hq
  change equation (q,b q) = equation (p,u) at hq
  unfold equation at hq
  linear_combination hq + hr

/-- Every regular point of the coefficient plane has four simultaneous smooth
root branches. A finite trace can use any local ordering of these branches. -/
theorem local_roots (p : ℂ × ℂ) (hd : disc p.1 p.2 ≠ 0) :
    ∃ l : Fin 4 → (ℂ × ℂ) → ℂ, (∀ i, ContDiffAt ℂ ⊤ (l i) p) ∧
      ∀ᶠ q in 𝓝 p, Function.Injective (fun i => l i q) ∧
        ∀ i, (l i q)^4 = q.1*(l i q)^2 + 2*q.2*(l i q)+3 := by
  obtain ⟨u, hinj, hroot⟩ := exists_simple_roots p.1 p.2 hd
  choose l he hs hq using fun i => root_branch p (u i) (hroot i) hd
  have distinct (i j : Fin 4) : ∀ᶠ q in 𝓝 p, i ≠ j → l i q ≠ l j q := by
    by_cases hij : i=j
    · simp [hij]
    have hne : l i p-l j p ≠ 0 := by simpa only [he] using sub_ne_zero.mpr (hinj.ne hij)
    have ht := ((hs i).continuousAt.sub (hs j).continuousAt).tendsto.eventually_ne hne
    exact ht.mono fun q h _ => sub_ne_zero.mp h
  refine ⟨l,hs,?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (distinct i)),
    eventually_all.mpr hq] with q h hrootq
  exact ⟨fun {i j} eq => by_contra (fun ne => h i j ne eq), hrootq⟩

end P10_A264947.RegularSpectrum
