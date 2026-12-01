import P10_A264947.TracedStokes

/-! The ordered-pair trace distinguishes the doubled and omitted roots while
summing over the twelve sheets independently of their numbering. -/
namespace P10_A264947.RegularSpectrum
open Finset Filter
open scoped Topology ContDiff

noncomputable def orderedPairTrace (p : ℂ × ℂ) (f : ℂ → ℂ → ℂ) : ℂ :=
  rootTrace p fun u => rootTrace p (fun v => if u=v then 0 else f u v)

theorem orderedPairTrace_eq (p : ℂ × ℂ) (l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=p.1*l i^2+2*p.2*l i+3) (f : ℂ → ℂ → ℂ) :
    orderedPairTrace p f = ∑ i, ∑ j, if i=j then 0 else f (l i) (l j) := by
  unfold orderedPairTrace
  rw [rootTrace_eq _ l hl hr]
  apply sum_congr rfl
  intro i _
  rw [rootTrace_eq _ l hl hr]
  simp only [hl.eq_iff]

/-- A marked-pair trace is continuous even if individual roots undergo
monodromy. No regularity of the summand on the diagonal is required. -/
theorem continuousAt_orderedPairTrace {Y : Type*} [TopologicalSpace Y] (p : Y → ℂ × ℂ)
    (x : Y) (hp : ContinuousAt p x) (hd : disc (p x).1 (p x).2 ≠ 0)
    (B : Y × ℂ × ℂ → ℂ)
    (hb : ∀ u v : ℂ, u^4=(p x).1*u^2+2*(p x).2*u+3 →
      v^4=(p x).1*v^2+2*(p x).2*v+3 → u≠v → ContinuousAt B (x,u,v)) :
    ContinuousAt (fun y => orderedPairTrace (p y) (fun u v => B (y,u,v))) x := by
  obtain ⟨l,hsm,hl⟩ := local_roots (p x) hd
  have near := hp.tendsto.eventually hl
  have atx := near.self_of_nhds
  let z (i : Fin 4) (y : Y) := l i (p y)
  have hc (i : Fin 4) : ContinuousAt (z i) x := (hsm i).continuousAt.comp hp
  have h : ContinuousAt (fun y => ∑ i : Fin 4, ∑ j : Fin 4,
      if i=j then 0 else B (y,z i y,z j y)) x := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    by_cases eq : i=j
    · simp [eq]
    · simp only [if_neg eq]
      exact (ContinuousAt.comp (f := fun y : Y => (y,z i y,z j y)) (x := x)
        (hb _ _ (atx.2 i) (atx.2 j) (atx.1.ne eq)) (continuousAt_id.prodMk ((hc i).prodMk (hc j)))).tendsto
  apply h.congr
  exact near.mono fun y hy => (orderedPairTrace_eq _ (fun i => l i (p y)) hy.1 hy.2 (fun u v => B (y,u,v))).symm

/-- Differentiate simultaneously along the two independent marked roots. -/
theorem hasDerivAt_orderedPairTrace {e f : ℝ → ℂ} {x : ℝ} {de df : ℂ}
    (he : HasDerivAt e de x) (hf : HasDerivAt f df x) (hd : disc (e x) (f x) ≠ 0)
    (B : ℝ → ℂ → ℂ → ℂ) (V : ℂ → ℂ → ℂ)
    (hb : ∀ u v : ℝ → ℂ, u x^4=e x*u x^2+2*f x*u x+3 →
      v x^4=e x*v x^2+2*f x*v x+3 → u x≠v x →
      HasDerivAt u (rootVelocity (e x) (f x) de df (u x)) x →
      HasDerivAt v (rootVelocity (e x) (f x) de df (v x)) x →
      HasDerivAt (fun t => B t (u t) (v t)) (V (u x) (v x)) x) :
    HasDerivAt (fun t => orderedPairTrace (e t,f t) (B t))
      (orderedPairTrace (e x,f x) V) x := by
  let p t := (e t,f t)
  have hp : HasDerivAt p (de,df) x := he.prodMk hf
  obtain ⟨l,hsm,hl⟩ := local_roots (p x) hd
  have near := hp.continuousAt.tendsto.eventually hl
  have atx := near.self_of_nhds
  let z (i : Fin 4) (t : ℝ) := l i (p t)
  have dz (i : Fin 4) : HasDerivAt (z i) (rootVelocity (e x) (f x) de df (z i x)) x :=
    branch_velocity he hf
      (((hsm i).differentiableAt (by simp) |>.restrictScalars ℝ).comp x hp.differentiableAt)
      hd (near.mono fun t ht => ht.2 i)
  have hs : HasDerivAt (fun t => ∑ i : Fin 4, ∑ j : Fin 4,
        if i=j then 0 else B t (z i t) (z j t))
      (∑ i : Fin 4, ∑ j : Fin 4, if i=j then 0 else V (z i x) (z j x)) x := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    by_cases eq : i=j
    · simpa only [eq,if_true] using hasDerivAt_const x (0:ℂ)
    · simp only [if_neg eq]
      exact hb _ _ (atx.2 i) (atx.2 j) (atx.1.ne eq) (dz i) (dz j)
  rw [orderedPairTrace_eq _ (fun i => l i (p x)) atx.1 atx.2]
  exact hs.congr_of_eventuallyEq (near.mono fun t ht =>
    orderedPairTrace_eq _ (fun i => l i (p t)) ht.1 ht.2 _)

end P10_A264947.RegularSpectrum
