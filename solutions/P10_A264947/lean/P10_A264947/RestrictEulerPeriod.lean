import P10_A264947.Type4RegularExact

namespace P10_A264947.EulerAction
open Mellin Finset

variable {K B : Type*} [Field K] [Field B] [Algebra K B]

/-- A differential certificate with regular primitives descends to the
actual integration algebra. The ambient integration functional may be
chosen freely, since it does not occur in the certificate. -/
theorem exact_restrict (S : Subalgebra K B) (P : ClosedPeriod K B) (Q : ClosedPeriod K S)
    (ht : ((Q.t : S) : B) = (P.t : B))
    (hx : ∀ x : S, ((Q.dx x : S) : B) = P.dx x.val)
    (hy : ∀ x : S, ((Q.dy x : S) : B) = P.dy x.val)
    (hd : ∀ x : S, ((Q.theta x : S) : B) = P.theta x.val)
    (op : List (List ℤ)) (f : S) (h : Type4.Hermite.ExactIn S P (action P op f.val)) :
    Exact Q (action Q op f) := by
  have coeff (l : List ℤ) : ((val (Q.t : S) l : S) : B) = val (P.t : B) l := by
    induction l with
    | nil => rfl
    | cons c cs ih =>
      change (((c:S) + (Q.t : S)*val (Q.t : S) cs : S) : B) = (c:B)+(P.t : B)*val (P.t:B) cs
      simp only [Subalgebra.coe_add,Subalgebra.coe_mul,SubringClass.coe_intCast,ih,ht]
  have iterate (k : ℕ) : ((Q.theta^[k] f : S) : B) = P.theta^[k] f.val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hd,ih]
  obtain ⟨a,ha,b,hb,eq⟩ := h
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,Subtype.ext ?_⟩
  simpa only [action,AddSubmonoidClass.coe_finsetSum,Subalgebra.coe_add,Subalgebra.coe_mul,
    coeff,iterate,hx,hy] using eq

end P10_A264947.EulerAction
