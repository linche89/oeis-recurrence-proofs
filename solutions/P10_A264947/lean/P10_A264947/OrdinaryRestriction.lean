import P10_A264947.RestrictEulerPeriod

namespace P10_A264947.EulerAction
open Mellin Finset
variable {K B : Type*} [Field K] [Field B] [Algebra K B]

/-- Restrict a finite differential operator with regular coefficients and
regular transverse primitives. Its iterated parameter map may be any map
respecting inclusion, in particular the ordinary parameter derivative. -/
theorem ordinary_exact_restrict (S : Subalgebra K B) (P : ClosedPeriod K B) (Q : ClosedPeriod K S)
    (hx : ∀ f : S, ((Q.dx f:S):B)=P.dx f.val)
    (hy : ∀ f : S, ((Q.dy f:S):B)=P.dy f.val)
    (D : B → B) (Ds : S → S) (compat : ∀ f:S, ((Ds f:S):B)=D f.val)
    {n : ℕ} (coeff : Fin n → S) (f : S)
    (h : Type4.Hermite.ExactIn S P (∑ i : Fin n,(coeff i).val*D^[i.val] f.val)) :
    Exact Q (∑ i : Fin n,coeff i*Ds^[i.val] f) := by
  have iterate (k : ℕ) : ((Ds^[k] f:S):B)=D^[k] f.val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',compat,ih]
  obtain ⟨u,hu,v,hv,eq⟩ := h
  refine ⟨⟨u,hu⟩,⟨v,hv⟩,Subtype.ext ?_⟩
  simpa only [AddSubmonoidClass.coe_finsetSum,Subalgebra.coe_mul,Subalgebra.coe_add,hx,hy,iterate] using eq

end P10_A264947.EulerAction
