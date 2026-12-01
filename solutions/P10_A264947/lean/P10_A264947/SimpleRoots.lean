import P10_A264947.RegularCoefficients
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Enumeration of the four distinct roots on the nonzero discriminant locus. -/

namespace P10_A264947.RegularSpectrum
open Polynomial

private theorem enumerate_quartic (e f : ℂ)
    (hsimple : ∀ u : ℂ, u^4 = e*u^2+2*f*u+3 → 4*u^3-2*e*u-2*f ≠ 0) :
    ∃ l : Fin 4 → ℂ, Function.Injective l ∧ ∀ i, (l i)^4 = e*(l i)^2+2*f*l i+3 := by
  classical
  let p : ℂ[X] := X^4-C e*X^2-C (2*f)*X-3
  have hd : p.natDegree = 4 := by unfold p; compute_degree!
  have hp : p ≠ 0 := by intro hz; simp [hz] at hd
  have val (u : ℂ) : p.eval u = u^4-e*u^2-2*f*u-3 := by simp [p]
  have val' (u : ℂ) : p.derivative.eval u = 4*u^3-2*e*u-2*f := by
    simp [p, derivative_sub, derivative_pow]; ring
  have hroots : ∀ u, p.IsRoot u → u^4=e*u^2+2*f*u+3 := by
    intro u hu
    change p.eval u=0 at hu
    rw [val] at hu
    linear_combination hu
  have hnd : p.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro u
    rw [p.count_roots]
    by_contra! h
    obtain ⟨h1,h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hp).mp h
    exact hsimple u (hroots _ h1) ((val' u).symm.trans h2)
  have hc : Fintype.card (↥p.roots.toFinset) = 4 := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnd,
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hd]
  let ix := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (ix i).val, Subtype.val_injective.comp ix.injective, ?_⟩
  intro i
  exact hroots _ ((mem_roots hp).mp (Multiset.mem_toFinset.mp (ix i).property))

/-- Off the discriminant locus the four roots admit a simple indexing by `Fin 4`. -/
theorem exists_simple_roots (e f : ℂ) (h : disc e f ≠ 0) :
    ∃ l : Fin 4 → ℂ, Function.Injective l ∧ ∀ i, (l i)^4 = e*(l i)^2+2*f*l i+3 := by
  apply enumerate_quartic
  intro u hu hz
  have hb := bezout_root e f u hu
  rw [hz, mul_zero] at hb
  exact h hb.symm

end P10_A264947.RegularSpectrum
