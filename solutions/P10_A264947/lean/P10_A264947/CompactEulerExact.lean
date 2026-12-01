import P10_A264947.CompactEulerAlgebra
import P10_A264947.Type4RegularExact

/-! Exactness of a compact Euler operator after checked jet reduction. -/

namespace P10_A264947.CompactEuler
open Finset Mellin
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem Data.initial_partial {D : Derivation K F F} {d T G S L Q N R}
    (h : Data D d T G S L Q N R) (J : ℕ → F) :
    partialError d 1 G S Q R J = Q d*jetError d 1 G S N J := by
  have first : rowSum d (R 1) J = G*S*rowSum d Q J + Q d*rowSum d (N 1) J := by
    simp only [rowSum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun i hi => by rw [h.startR i (mem_range.mp hi)]; ring)
  have qs : rowSum (d+1) Q J = rowSum d Q J + Q d*J d := by simp [rowSum,sum_range_succ]
  simp only [partialError,jetError,pow_one,Nat.add_sub_cancel,first,qs]
  ring

theorem Data.partial_step {D : Derivation K F F} {d T G S L Q N R}
    (h : Data D d T G S L Q N R) (J : ℕ → F) (n : ℕ) (hn : 1 ≤ n) (hT : n<T) :
    partialError d (n+1) G S Q R J =
      S*partialError d n G S Q R J + Q (d+n)*jetError d (n+1) G S N J := by
  have next : rowSum d (R (n+1)) J = S*rowSum d (R n) J + Q (d+n)*rowSum d (N (n+1)) J := by
    simp only [rowSum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun i hi => by rw [h.nextR n hn hT i (mem_range.mp hi)]; ring)
  have qs : rowSum (d+(n+1)) Q J = rowSum (d+n) Q J + Q (d+n)*J (d+n) := by
    rw [show d+(n+1)=(d+n)+1 by omega]
    exact sum_range_succ _ _
  simp only [partialError,jetError,qs,next,pow_succ,show d+(n+1)-1=d+n by omega]
  ring

/-- All scalars needed to transport exactness. Only the last numerator of
each proper intermediate jet is used as a multiplier of the base equation. -/
structure Scalars (A : Subring F) (D : Derivation K F F) (d T : ℕ) (G S : F)
    (Q : ℕ → F) (N : ℕ → ℕ → F) : Prop where
  factorG : G∈A
  factorS : S∈A
  inverseG : G⁻¹∈A
  inverseS : S⁻¹∈A
  diffG : D G∈A
  diffS : D S∈A
  last : ∀ n, 1 ≤ n → n<T → N n (d-1)∈A
  compact : ∀ k, k<d+T → Q k∈A

theorem Data.errors_mem {D : Derivation K F F} {d T G S L Q N R} (h : Data D d T G S L Q N R)
    (A : Subring F) (M : AddSubgroup F) (deriv : ∀ f∈M,D f∈M)
    (multiply : ∀ a∈A, ∀ f∈M, a*f∈M) (sc : Scalars A D d T G S Q N)
    (hG : G≠0) (φ : F) (base : rowSum (d+1) L (jet D φ)∈M)
    (n : ℕ) (hn : 1 ≤ n) (hT : n ≤ T) :
    jetError d n G S N (jet D φ) ∈ M ∧ partialError d n G S Q R (jet D φ) ∈ M := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases zero : n=0
    · subst n
      change jetError d 1 G S N (jet D φ) ∈ M ∧ partialError d 1 G S Q R (jet D φ) ∈ M
      rw [h.initial_partial,h.initial_jet]
      exact ⟨base,multiply _ (sc.compact d (by omega)) _ base⟩
    · have hn' : 1 ≤ n := by omega
      obtain ⟨prior,acc⟩ := ih hn' (by omega)
      have diff := deriv _ prior
      have mult : S*D G+(n:F)*G*D S∈A := A.add_mem (A.mul_mem sc.factorS sc.diffG)
        (A.mul_mem (A.mul_mem (natCast_mem A n) sc.factorG) sc.diffS)
      have cleared : G*jetError d (n+1) G S N (jet D φ)∈M := by
        rw [h.jet_step φ n hn' (by omega)]
        exact M.add_mem (M.sub_mem (multiply _ (A.mul_mem sc.factorG sc.factorS) _ diff)
          (multiply _ mult _ prior)) (multiply _ (sc.last n hn' (by omega)) _ base)
      have j : jetError d (n+1) G S N (jet D φ) ∈ M := by
        simpa only [←mul_assoc,inv_mul_cancel₀ hG,one_mul] using multiply _ sc.inverseG _ cleared
      rw [h.partial_step _ n hn' (by omega)]
      exact ⟨j,M.add_mem (multiply _ sc.factorS _ acc) (multiply _ (sc.compact (d+n) (by omega)) _ j)⟩

private theorem inverse_denominator {A : Subring F} {G S : F} (hG : G⁻¹∈A) (hS : S⁻¹∈A) (n : ℕ) :
    (G*S^n)⁻¹∈A := by
  rw [mul_inv_rev,←inv_pow]
  exact A.mul_mem (A.pow_mem hS _) hG

/-- Each rational jet differs from its reduced row by an exact term. -/
theorem Data.jet_quotient_mem {D : Derivation K F F} {d T G S L Q N R} (h : Data D d T G S L Q N R)
    (A : Subring F) (M : AddSubgroup F) (deriv : ∀ f∈M,D f∈M)
    (multiply : ∀ a∈A, ∀ f∈M, a*f∈M) (sc : Scalars A D d T G S Q N)
    (hG : G≠0) (hS : S≠0) (φ : F) (base : rowSum (d+1) L (jet D φ)∈M)
    (n : ℕ) (hn : 1 ≤ n) (hT : n ≤ T) :
    jet D φ (d+n-1) - rowSum d (N n) (jet D φ)/(G*S^n) ∈ M := by
  have e := (h.errors_mem A M deriv multiply sc hG φ base n hn hT).1
  have hh := multiply _ (inverse_denominator sc.inverseG sc.inverseS n) _ e
  have den : G*S^n ≠ 0 := mul_ne_zero hG (pow_ne_zero n hS)
  unfold jetError at hh
  rwa [mul_sub,←mul_assoc,inv_mul_cancel₀ den,one_mul,mul_comm _ (rowSum ..),←div_eq_mul_inv] at hh

/-- A zero terminal row gives the full compact operator in the stable space. -/
theorem Data.compact_mem {D : Derivation K F F} {d T G S L Q N R} (h : Data D d T G S L Q N R)
    (A : Subring F) (M : AddSubgroup F) (deriv : ∀ f∈M,D f∈M)
    (multiply : ∀ a∈A, ∀ f∈M, a*f∈M) (sc : Scalars A D d T G S Q N)
    (hG : G≠0) (hS : S≠0) (φ : F) (base : rowSum (d+1) L (jet D φ)∈M) :
    rowSum (d+T) Q (jet D φ)∈M := by
  have e := (h.errors_mem A M deriv multiply sc hG φ base T h.count_pos le_rfl).2
  have fin : rowSum d (R T) (jet D φ)=0 :=
    sum_eq_zero (fun i hi => by rw [h.finish i (mem_range.mp hi),zero_mul])
  rw [partialError,fin,sub_zero] at e
  have eh := multiply _ (inverse_denominator sc.inverseG sc.inverseS T) _ e
  simpa only [←mul_assoc,inv_mul_cancel₀ (mul_ne_zero hG (pow_ne_zero T hS)),one_mul] using eh

/-- Coefficients whose products preserve regular transverse primitives. -/
def scalarRing (reg : Subalgebra K F) (P : ClosedPeriod K F) : Subring F where
  carrier := {a | a∈reg ∧ P.dx a=0 ∧ P.dy a=0}
  zero_mem' := ⟨reg.zero_mem,by simp,by simp⟩
  one_mem' := ⟨reg.one_mem,by simp,by simp⟩
  add_mem' := fun ha hb => ⟨reg.add_mem ha.1 hb.1,by rw [map_add,ha.2.1,hb.2.1,zero_add],
    by rw [map_add,ha.2.2,hb.2.2,zero_add]⟩
  neg_mem' := fun ha => ⟨reg.neg_mem ha.1,by rw [map_neg,ha.2.1,neg_zero],
    by rw [map_neg,ha.2.2,neg_zero]⟩
  mul_mem' := fun ha hb => ⟨reg.mul_mem ha.1 hb.1,by rw [Derivation.leibniz,ha.2.1,hb.2.1]; simp,
    by rw [Derivation.leibniz,ha.2.2,hb.2.2]; simp⟩

def regularGroup (reg : Subalgebra K F) (P : ClosedPeriod K F) : AddSubgroup F where
  carrier := {a | Type4.Hermite.ExactIn reg P a}
  zero_mem' := ⟨0,reg.zero_mem,0,reg.zero_mem,by simp⟩
  add_mem' := Type4.Hermite.plus_mem_exact
  neg_mem' := by
    rintro x ⟨u,hu,v,hv,e⟩
    exact ⟨-u,reg.neg_mem hu,-v,reg.neg_mem hv,by rw [e,map_neg,map_neg]; ring⟩

theorem scalar_val (reg : Subalgebra K F) (P : ClosedPeriod K F) (ht : (P.t:F)∈reg)
    (p : List ℤ) : EulerAction.val (P.t:F) p ∈ scalarRing reg P :=
  ⟨Type4.Hermite.val_mem reg ht p,EulerAction.val_constant P.dx _ P.dx_t p,
    EulerAction.val_constant P.dy _ P.dy_t p⟩

theorem scalar_inverse {reg : Subalgebra K F} {P : ClosedPeriod K F} {a : F}
    (ha : a∈scalarRing reg P) (hi : a⁻¹∈reg) : a⁻¹∈scalarRing reg P := by
  obtain ⟨_,hx,hy⟩ := ha
  exact ⟨hi,by rw [Derivation.leibniz_inv,hx]; simp,by rw [Derivation.leibniz_inv,hy]; simp⟩

theorem scalar_derivative {reg : Subalgebra K F} {P : ClosedPeriod K F}
    (stable : ∀ a∈reg,P.theta a∈reg) (cx : Function.Commute P.theta P.dx)
    (cy : Function.Commute P.theta P.dy) {a : F} (ha : a∈scalarRing reg P) :
    P.theta a∈scalarRing reg P := by
  obtain ⟨hr,hx,hy⟩ := ha
  exact ⟨stable _ hr,by rw [←cx,hx,map_zero],by rw [←cy,hy,map_zero]⟩

/-- Coefficient conditions for ordinary list-encoded polynomials in the
Mellin coordinate. Only the two inverse factors need added regularity. -/
theorem polynomial_scalars (reg : Subalgebra K F) (P : ClosedPeriod K F)
    (stable : ∀ a∈reg,P.theta a∈reg) (cx : Function.Commute P.theta P.dx)
    (cy : Function.Commute P.theta P.dy) (ht : (P.t:F)∈reg) (d T : ℕ)
    (g s : List ℤ) (q : ℕ → List ℤ) (num : ℕ → ℕ → List ℤ)
    (ig : (EulerAction.val (P.t:F) g)⁻¹∈reg) (is' : (EulerAction.val (P.t:F) s)⁻¹∈reg) :
    Scalars (scalarRing reg P) P.theta d T (EulerAction.val (P.t:F) g)
      (EulerAction.val (P.t:F) s) (fun k => EulerAction.val (P.t:F) (q k))
      (fun n i => EulerAction.val (P.t:F) (num n i)) :=
  ⟨scalar_val reg P ht g,scalar_val reg P ht s,scalar_inverse (scalar_val reg P ht g) ig,
   scalar_inverse (scalar_val reg P ht s) is',scalar_derivative stable cx cy (scalar_val reg P ht g),
   scalar_derivative stable cx cy (scalar_val reg P ht s),
   fun n _ _ => scalar_val reg P ht _, fun k _ => scalar_val reg P ht _⟩

/-- Reduction of the compact operator with both transverse primitives in
the selected regular subalgebra, at every Euler order. -/
theorem regular_exact (reg : Subalgebra K F) (P : ClosedPeriod K F)
    (stable : ∀ a∈reg,P.theta a∈reg) (cx : Function.Commute P.theta P.dx)
    (cy : Function.Commute P.theta P.dy) {d T G S L Q N R}
    (h : Data P.theta d T G S L Q N R) (sc : Scalars (scalarRing reg P) P.theta d T G S Q N)
    (hG : G≠0) (hS : S≠0) (φ : F)
    (base : Type4.Hermite.ExactIn reg P (rowSum (d+1) L (jet P.theta φ))) :
    Type4.Hermite.ExactIn reg P (rowSum (d+T) Q (jet P.theta φ)) := by
  apply h.compact_mem (scalarRing reg P) (regularGroup reg P) _ _ sc hG hS φ base
  · intro f hf
    exact Type4.Hermite.derive_exact P.theta stable cx cy hf
  · intro a ha f hf
    obtain ⟨hr,hx,hy⟩ := ha
    exact Type4.Hermite.scaled_exact hf hr hx hy

theorem exactIn_top_iff (P : ClosedPeriod K F) (f : F) :
    Type4.Hermite.ExactIn (⊤ : Subalgebra K F) P f ↔ EulerAction.Exact P f := by
  constructor
  · rintro ⟨a,_,b,_,h⟩; exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩; exact ⟨a,by simp,b,by simp,h⟩

end P10_A264947.CompactEuler
