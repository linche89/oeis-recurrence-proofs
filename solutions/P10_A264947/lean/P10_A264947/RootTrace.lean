import P10_A264947.LocalRoots
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Finite sums on the simple quartic cover descend to the coefficient plane.
Along a real curve the derivative of a trace is the trace of the derivatives
on the four local sheets. -/
namespace P10_A264947.RegularSpectrum
open Filter Finset Polynomial
open scoped Topology ContDiff

noncomputable def spectralQuartic (p : ℂ × ℂ) : ℂ[X] :=
  X^4-C p.1*X^2-C (2*p.2)*X-3

noncomputable def rootTrace (p : ℂ × ℂ) (f : ℂ → ℂ) : ℂ :=
  ∑ u ∈ (spectralQuartic p).roots.toFinset, f u

theorem rootTrace_eq (p : ℂ × ℂ) (l : Fin 4 → ℂ) (hi : Function.Injective l)
    (hr : ∀ i, (l i)^4=p.1*(l i)^2+2*p.2*l i+3) (f : ℂ → ℂ) :
    rootTrace p f = ∑ i, f (l i) := by
  classical
  have hd : (spectralQuartic p).natDegree=4 := by unfold spectralQuartic; compute_degree!
  have hn : spectralQuartic p ≠ 0 := by intro h; simp [h] at hd
  have he : univ.image l = (spectralQuartic p).roots.toFinset := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hn).mpr
      change (spectralQuartic p).eval (l i)=0
      simp [spectralQuartic, hr i]
      ring
    · rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin, ← hd]
      exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  rw [rootTrace, ← he, sum_image (fun _ _ _ _ h => hi h)]

/-- Velocity of a simple root along a differentiable curve of coefficients. -/
noncomputable def rootVelocity (e f de df u : ℂ) :=
  (de*u^2+2*df*u)/(4*u^3-2*e*u-2*f)

theorem branch_velocity {e f z : ℝ → ℂ} {x : ℝ} {de df : ℂ}
    (he : HasDerivAt e de x) (hf : HasDerivAt f df x) (hz : DifferentiableAt ℝ z x)
    (hs : disc (e x) (f x) ≠ 0)
    (hr : ∀ᶠ s in 𝓝 x, z s^4=e s*z s^2+2*f s*z s+3) :
    HasDerivAt z (rootVelocity (e x) (f x) de df (z x)) x := by
  have h := hz.hasDerivAt
  have hl := (h.pow 4).deriv
  have hh := (((he.mul (h.pow 2)).add ((hf.const_mul 2).mul h)).add_const 3).deriv
  change deriv (fun t => z t^4) x = _ at hl
  change deriv (fun t => e t*z t^2+2*f t*z t+3) x = _ at hh
  have hr' : (fun t => z t^4) =ᶠ[𝓝 x] fun t => e t*z t^2+2*f t*z t+3 := hr
  have eq := hr'.deriv_eq
  rw [hl, hh] at eq
  have hk : 4*z x^3-2*e x*z x-2*f x ≠ 0 := by
    intro ha
    have b := bezout_root (e x) (f x) (z x) hr.self_of_nhds
    exact hs (b.symm.trans (by rw [ha,mul_zero]))
  have hv : deriv z x = rootVelocity (e x) (f x) de df (z x) := by
    apply (eq_div_iff hk).mpr
    simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat] at eq
    linear_combination eq
  rwa [← hv]

set_option maxHeartbeats 450000 in
/-- Differentiate a root sum using only derivatives of the summand along
local root curves. The output has a single value even if the roots permute
as one travels around a closed path. -/
theorem hasDerivAt_rootTrace {e f : ℝ → ℂ} {x : ℝ} {de df : ℂ}
    (he : HasDerivAt e de x) (hf : HasDerivAt f df x) (hs : disc (e x) (f x) ≠ 0)
    (B : ℝ → ℂ → ℂ) (V : ℂ → ℂ)
    (hb : ∀ z : ℝ → ℂ, z x^4=e x*z x^2+2*f x*z x+3 →
      HasDerivAt z (rootVelocity (e x) (f x) de df (z x)) x →
      HasDerivAt (fun t => B t (z t)) (V (z x)) x) :
    HasDerivAt (fun t => rootTrace (e t,f t) (B t)) (rootTrace (e x,f x) V) x := by
  let p t := (e t, f t)
  have hp : HasDerivAt p (de,df) x := he.prodMk hf
  obtain ⟨l, hsm, hlocal⟩ := local_roots (p x) hs
  have near := hp.continuousAt.tendsto.eventually hlocal
  have atx := near.self_of_nhds
  let z (i : Fin 4) (t : ℝ) := l i (p t)
  have each (i : Fin 4) : HasDerivAt (fun t => B t (z i t)) (V (z i x)) x := by
    have hroot : ∀ᶠ t in 𝓝 x, (z i t)^4=e t*(z i t)^2+2*f t*z i t+3 :=
      near.mono fun t h => h.2 i
    have hdiff : DifferentiableAt ℝ (z i) x :=
      ((hsm i).differentiableAt (by simp) |>.restrictScalars ℝ).comp x hp.differentiableAt
    exact hb (z i) hroot.self_of_nhds (branch_velocity he hf hdiff hs hroot)
  rw [rootTrace_eq (p x) _ atx.1 atx.2 V]
  have hsum : HasDerivAt (fun t => ∑ i : Fin 4, B t (z i t)) (∑ i : Fin 4, V (z i x)) x :=
    HasDerivAt.fun_sum fun i _ => each i
  exact hsum.congr_of_eventuallyEq (near.mono fun t h => rootTrace_eq (p t) (fun i => z i t)
    h.1 h.2 (B t))

/-- A summand continuous at each of the roots gives a continuous trace, with
no continuity assumption on any global enumeration of the roots. -/
theorem continuousAt_rootTrace {Y : Type*} [TopologicalSpace Y] (p : Y → ℂ × ℂ) (x : Y)
    (hp : ContinuousAt p x) (hd : disc (p x).1 (p x).2 ≠ 0) (B : Y × ℂ → ℂ)
    (hb : ∀ u : ℂ, u^4=(p x).1*u^2+2*(p x).2*u+3 → ContinuousAt B (x,u)) :
    ContinuousAt (fun y => rootTrace (p y) (fun u => B (y,u))) x := by
  obtain ⟨l,hsm,hl⟩ := local_roots (p x) hd
  have near := hp.tendsto.eventually hl
  have atx := near.self_of_nhds
  have hc : ContinuousAt (fun y => ∑ i : Fin 4, B (y,l i (p y))) x := by
    apply tendsto_finsetSum
    intro i _
    have hg : ContinuousAt (fun y : Y => (y,l i (p y))) x :=
      continuousAt_id.prodMk ((hsm i).continuousAt.comp hp)
    have he : ContinuousAt (fun y : Y => B (y,l i (p y))) x :=
      ContinuousAt.comp (f := fun q : Y => (q,l i (p q))) (x := x) (hb _ (atx.2 i)) hg
    exact he.tendsto
  apply hc.congr
  exact near.mono fun y h => (rootTrace_eq (p y) (fun i => l i (p y)) h.1 h.2
    (fun u => B (y,u))).symm

end P10_A264947.RegularSpectrum
