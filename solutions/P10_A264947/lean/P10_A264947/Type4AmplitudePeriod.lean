import P10_A264947.Type4Amplitude
import P10_A264947.Mellin

/-! The relative X-primitive of the original type-4 amplitude disappears
under each logarithmic moment of a closed period. -/
namespace P10_A264947.Type4
open Grid Mellin

/-- The H₄ input and the initial Hermite row have equal moments for every
integer index. The logarithmic unit of the period is the chart coordinate t. -/
theorem raw_moment_eq {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F]
    [Algebra ℚ K] [Algebra K F] [Algebra ℚ F] [IsScalarTower ℚ K F]
    (P : ClosedPeriod K F) (v : Axis → F)
    (hx : ∀ j, P.dx (v j) = if j = Axis.X then 1 else 0)
    (ht : v Axis.t = (P.t : F))
    (s : F) (hs : s^2 = delta.eval v) (hne : s ≠ 0)
    (hH : amplitudeDenominator (v .y) (v .t) ≠ 0)
    (hG : hermitePoleProduct (v .y) (v .t) ≠ 0) (n : ℤ) :
    let x := v Axis.X
    let y := v Axis.y
    let t := v Axis.t
    let H := amplitudeDenominator y t
    let G := hermitePoleProduct y t
    moment P n ((x+2-y-2*t)^4/H^3/s) =
      moment P n (∑ i : Fin 3, rawNumerator v i/G^3*(x^i.val/s)) := by
  have htn : v Axis.t ≠ 0 := by rw [ht]; exact P.t.ne_zero
  have he := raw_amplitude_exact v (P.dx.restrictScalars ℚ) hx s hs hne htn hH hG
  let B := xPrimitive (v .X) (2-v .y-2*v .t) (chartCoeff v)*s /
    (amplitudeDenominator (v .y) (v .t))^3
  have hz : moment P n (P.dx B) = 0 := by
    simpa only [map_zero, add_zero] using moment_divergence P n B 0
  dsimp only at he ⊢
  rw [he]
  change moment P n (_ + P.dx B) = _
  have hadd (f g : F) : moment P n (f+g) = moment P n f + moment P n g := by
    simp [moment, mul_add]
  rw [hadd, hz, add_zero]

end P10_A264947.Type4
