import P10_A264947.CompactEulerExact

/-! Passing finite integer polynomial identities to the Euler derivation in
the function field of a parameter chart. -/

namespace P10_A264947.CompactEuler
open Finset EulerAction Mellin

/-- Coefficient identities evaluated in any commutative ring. Formal
Euler derivatives are represented by the checked integer list operation. -/
structure EvaluatedData {A : Type*} [CommRing A] (x : A) (d T : ℕ) (g s : List ℤ)
    (l q : ℕ → List ℤ) (num remn : ℕ → ℕ → List ℤ) : Prop where
  degree_pos : 0<d
  count_pos : 0<T
  leading : val x (l d)=val x g * val x s
  startN : ∀ i<d, val x (num 1 i) = - val x (l i)
  startR : ∀ i<d, val x (remn 1 i)=
    val x g*val x s*val x (q i)+val x (q d)*val x (num 1 i)
  nextN : ∀ n, 1 ≤ n → n<T → ∀ i<d,
    val x g*val x (num (n+1) i) =
      val x g*val x s*(val x (Checks.ptheta (num n i)) + if i=0 then 0 else val x (num n (i-1))) -
      (val x s*val x (Checks.ptheta g)+(n:A)*val x g*val x (Checks.ptheta s))*val x (num n i) -
      val x (l i)*val x (num n (d-1))
  nextR : ∀ n, 1 ≤ n → n<T → ∀ i<d, val x (remn (n+1) i) =
    val x s*val x (remn n i)+val x (q (d+n))*val x (num (n+1) i)
  finish : ∀ i<d, val x (remn T i)=0

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem EvaluatedData.data (P : ClosedPeriod K F) {d T g s l q num remn}
    (h : EvaluatedData (P.t:F) d T g s l q num remn) :
    Data P.theta d T (val (P.t:F) g) (val (P.t:F) s) (fun k => val (P.t:F) (l k))
      (fun k => val (P.t:F) (q k)) (fun n i => val (P.t:F) (num n i))
      (fun n i => val (P.t:F) (remn n i)) := by
  refine ⟨h.degree_pos,h.count_pos,h.leading,h.startN,h.startR,?_,h.nextR,h.finish⟩
  intro n hn hT i hi
  simpa only [previous,ptheta_eval] using h.nextN n hn hT i hi

/-- Exact compact operator, expressed through the same action on integer
coefficient rows as ordinary-to-Euler conversion and inverse Mellin. -/
theorem regular_action_exact (reg : Subalgebra K F) (P : ClosedPeriod K F)
    (stable : ∀ a∈reg,P.theta a∈reg) (cx : Function.Commute P.theta P.dx)
    (cy : Function.Commute P.theta P.dy) (ht : (P.t:F)∈reg) {d T : ℕ}
    (base compact : List (List ℤ)) (dBase : base.length=d+1) (dCompact : compact.length=d+T)
    (g s : List ℤ) (num remn : ℕ → ℕ → List ℤ)
    (data : EvaluatedData (P.t:F) d T g s (fun k => base.getD k []) (fun k => compact.getD k []) num remn)
    (g0 : val (P.t:F) g≠0) (s0 : val (P.t:F) s≠0)
    (ig : (val (P.t:F) g)⁻¹∈reg) (is' : (val (P.t:F) s)⁻¹∈reg) (φ : F)
    (orig : Type4.Hermite.ExactIn reg P (action P base φ)) :
    Type4.Hermite.ExactIn reg P (action P compact φ) := by
  change Type4.Hermite.ExactIn reg P (rowSum base.length
    (fun k => val (P.t:F) (base.getD k [])) (jet P.theta φ)) at orig
  change Type4.Hermite.ExactIn reg P (rowSum compact.length
    (fun k => val (P.t:F) (compact.getD k [])) (jet P.theta φ))
  rw [dCompact]
  rw [dBase] at orig
  exact regular_exact reg P stable cx cy (data.data P)
    (polynomial_scalars reg P stable cx cy ht d T g s (fun k => compact.getD k []) num ig is') g0 s0 φ orig

end P10_A264947.CompactEuler
