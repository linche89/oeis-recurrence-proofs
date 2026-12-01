import P10_A264947.Type211CompactBridge
import P10_A264947.CompactEulerVerified211

/-! The checked finite compact certificate applied on a regular type-211 chart. -/
namespace P10_A264947.Type211.Hermite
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
    (hg : EulerAction.val (P.t:F) G211 ≠ 0) (hs : EulerAction.val (P.t:F) S211 ≠ 0)
    (ig : (EulerAction.val (P.t:F) G211)⁻¹ ∈ S) (is' : (EulerAction.val (P.t:F) S211)⁻¹ ∈ S) :
    Type4.Hermite.ExactIn S P (action P target211 (chartAmplitude v s)) :=
  compact_exactIn_of_trace trace211 S P D v s hx hy ht cx cy hθ hcoord regular incl stable hg hs ig is'

end P10_A264947.Type211.Hermite
