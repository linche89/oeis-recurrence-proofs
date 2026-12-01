import P10_A264947.Type31CompactBridge
import P10_A264947.CompactEulerData31

/-! The checked finite compact certificate applied on a regular type-31 chart. -/
namespace P10_A264947.Type31.Hermite
open Grid Mellin Finset CompactEuler EulerAction
variable {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F]

/-- The actual compact operator is transversely exact in the prescribed algebra. -/
theorem compact_exactIn (S : Subalgebra K F) (P : ClosedPeriod K F) (D : Derivation K F F) (v : Axis → F) (s : F)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hy : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cy : Function.Commute D P.dy)
    (hθ : ∀ f, P.theta f=(P.t:F)*D f) (hcoord : v .t=(P.t:F))
    (regular : ChartRegular v s) (incl : chartSubalgebra K v s ≤ S)
    (stable : ∀ a∈S, D a∈S)
    (hg : EulerAction.val (P.t:F) G31 ≠ 0) (hs : EulerAction.val (P.t:F) S31 ≠ 0)
    (ig : (EulerAction.val (P.t:F) G31)⁻¹ ∈ S) (is' : (EulerAction.val (P.t:F) S31)⁻¹ ∈ S) :
    Type4.Hermite.ExactIn S P (action P target31 (chartAmplitude v s)) :=
  compact_exactIn_of_data S P D v s hx hy ht cx cy hθ hcoord regular incl stable hg hs ig is'
    (compactData31 (P.t:F))

end P10_A264947.Type31.Hermite
