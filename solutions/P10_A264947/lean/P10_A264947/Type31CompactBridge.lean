import P10_A264947.Type31RegularExact
import P10_A264947.CompactEulerColumns
import P10_A264947.CompactEulerTrace
import Mathlib.Algebra.Module.Rat

/-! Transfer of the original type-31 Hermite operator to the primitive Euler
table and then the compact table, keeping the transverse primitives in S. -/
namespace P10_A264947.Type31.Hermite
open Grid Mellin Finset CompactEuler EulerAction
variable {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F]

/-- Restricting scalars to the prime field can be done before specializing to
the concrete quadratic function field. -/
theorem ordinary_exactIn_from_chart (P : ClosedPeriod K F) (D : Derivation K F F) (v : Axis → F) (s : F)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hy : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cy : Function.Commute D P.dy) (h : ChartRegular v s) :
    Type4.Hermite.ExactIn (chartSubalgebra K v s) P
      (∑ k : Fin 17, (operatorCoeff k.val).eval v * D^[k.val] (chartAmplitude v s)) :=
  ordinary_exactIn P D v s hx hy ht cx cy h

theorem primitive_euler_exactIn (S : Subalgebra K F) (P : ClosedPeriod K F) (D : Derivation K F F) (v : Axis → F) (s : F)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hy : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cy : Function.Commute D P.dy)
    (hθ : ∀ f, P.theta f=(P.t:F)*D f) (hcoord : v .t=(P.t:F))
    (regular : ChartRegular v s) (incl : chartSubalgebra K v s ≤ S) :
    Type4.Hermite.ExactIn S P (action P base31 (chartAmplitude v s)) := by
  have tmem : (P.t:F) ∈ S := hcoord ▸ incl (Elliptic.coordinate_mem poleExpr v s .t)
  apply OrdinaryEulerBridge.exact_of_check 16 6 base31 operator31.differential ordinaryColumns31
    S P D hθ tmem
  have coeff (k : Fin 17) : (operatorCoeff k.val).eval v =
      EulerAction.val (P.t:F) (operator31.differential.getD k.val []) := by
    rw [← hcoord]
    exact coefficientPoly_eval v _
  obtain ⟨x,hxm,y,hym,he⟩ := ordinary_exactIn_from_chart P D v s hx hy ht cx cy regular
  exact ⟨x,incl hxm,y,incl hym,by simpa only [coeff] using he⟩

theorem compact_exactIn_of_data
    (S : Subalgebra K F) (P : ClosedPeriod K F) (D : Derivation K F F) (v : Axis → F) (s : F)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hy : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cy : Function.Commute D P.dy)
    (hθ : ∀ f, P.theta f=(P.t:F)*D f) (hcoord : v .t=(P.t:F))
    (regular : ChartRegular v s) (incl : chartSubalgebra K v s ≤ S)
    (stable : ∀ a∈S, D a∈S)
    (hg : EulerAction.val (P.t:F) G31 ≠ 0) (hs : EulerAction.val (P.t:F) S31 ≠ 0)
    (ig : (EulerAction.val (P.t:F) G31)⁻¹ ∈ S) (is' : (EulerAction.val (P.t:F) S31)⁻¹ ∈ S)
    (data : ∃ num remn, EvaluatedData (P.t:F) 16 234 G31 S31 (Packed.lrow base31) (Packed.lrow target31) num remn) :
    Type4.Hermite.ExactIn S P (action P target31 (chartAmplitude v s)) := by
  obtain ⟨num,remn,cert⟩ := data
  have tmem : (P.t:F) ∈ S := hcoord ▸ incl (Elliptic.coordinate_mem poleExpr v s .t)
  have comm (d : Derivation K F F) (hd : d (P.t:F)=0) (cd : Function.Commute D d) :
      Function.Commute P.theta d := by
    intro a
    simp only [hθ,Derivation.leibniz,smul_eq_mul,hd,mul_zero,add_zero,cd a]
  exact regular_action_exact S P (fun a ha => hθ a ▸ S.mul_mem tmem (stable a ha))
    (comm _ P.dx_t cx) (comm _ P.dy_t cy) tmem base31 target31
    dimensions31.1 (by simp [target31,inverseMellin]) G31 S31 num remn cert hg hs ig is' _
    (primitive_euler_exactIn S P D v s hx hy ht cx cy hθ hcoord regular incl)

theorem compact_exactIn_of_trace
    (traceCheck : ∃ bits height, Packed.checkTrace bits height 16 234 G31 S31 base31 target31=true)
    (S : Subalgebra K F) (P : ClosedPeriod K F) (D : Derivation K F F) (v : Axis → F) (s : F)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hy : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cy : Function.Commute D P.dy)
    (hθ : ∀ f, P.theta f=(P.t:F)*D f) (hcoord : v .t=(P.t:F))
    (regular : ChartRegular v s) (incl : chartSubalgebra K v s ≤ S)
    (stable : ∀ a∈S, D a∈S)
    (hg : EulerAction.val (P.t:F) G31 ≠ 0) (hs : EulerAction.val (P.t:F) S31 ≠ 0)
    (ig : (EulerAction.val (P.t:F) G31)⁻¹ ∈ S) (is' : (EulerAction.val (P.t:F) S31)⁻¹ ∈ S) :
    Type4.Hermite.ExactIn S P (action P target31 (chartAmplitude v s)) := by
  obtain ⟨bits,height,h⟩ := traceCheck
  apply compact_exactIn_of_data S P D v s hx hy ht cx cy hθ hcoord regular incl stable hg hs ig is'
  exact ⟨_,_,Packed.evaluatedData_of_trace bits height 16 234 G31 S31 base31 target31 (by decide) (by decide) h (P.t:F)⟩

end P10_A264947.Type31.Hermite
