import P10_A264947.RationalCoordinates
import P10_A264947.Type4Localized
import Mathlib.Algebra.Module.Rat

/-! Specialization of the full Hermite-Ore certificate to the genuine
three-parameter marked-root function field. -/
namespace P10_A264947.Type4.RationalChart
open Grid Mellin EulerAction Hermite Finset

section CharacteristicZero
variable {k A : Type*} [Field k] [CharZero k] [Field A] [CharZero A] [Algebra k A]

private theorem deriv_over_prime_field (v : Axis → A) (s : A) (hs : s^2 = delta.eval v) (h0 : s ≠ 0)
    (D : Derivation k A A) (a : Axis) (hv : ∀ j, D (v j) = if j=a then 1 else 0)
    {f : A} (hf : f ∈ chartAlgebra k v s) : D f ∈ chartAlgebra k v s := by
  exact derivative_mem v s hs h0 D (D.restrictScalars ℚ) (fun _ => rfl) a hv hf

private theorem divergence_over_prime_field (check : Checks.ore4_check = true)
    (Dx Dy D : Derivation k A A) (v : Axis → A) (h : ChartRegular v)
    (hx : ∀ i, Dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, Dy (v i) = if i = Axis.y then 1 else 0)
    (hD : ∀ i, D (v i) = if i = Axis.t then 1 else 0)
    (cx : Function.Commute D Dx) (cy : Function.Commute D Dy)
    (t : Aˣ) (ht : v .t = (t : A)) (s : A) (hs : s^2 = delta.eval v) (hs0 : s ≠ 0)
    (pole : val (v .t) denominator ≠ 0) :
    ∃ bx ∈ chartAlgebra k v s, ∃ by_ ∈ chartAlgebra k v s,
      (∑ j : Fin 6, ∑ k : Fin type4Q.length, (((type4Q.getD k []).getD (5-j.val) 0 : ℤ) : A) *
        (((t ^ ((5-j.val : ℕ) : ℤ) : Aˣ) : A) *
          ((fun g : A => (t : A)*D g)^[k.val]) (chartAmplitude v s))) = Dx bx + Dy by_ :=
  regular_divergence check Dx Dy D v h hx hy hD cx cy t ht s hs hs0 pole

end CharacteristicZero

theorem chartAlgebra_chartDeriv (a : Axis) {f : F}
    (hf : f ∈ chartAlgebra ℂ genericCoords genericRoot) :
    chartDeriv a f ∈ chartAlgebra ℂ genericCoords genericRoot :=
  deriv_over_prime_field genericCoords genericRoot generic_root_sq generic_root_ne
    (chartDeriv a) a (chartDeriv_coord a) hf

theorem localized_certificate (check : Checks.ore4_check = true)
    (h : ChartRegular genericCoords) (hp : val (genericCoords .t) denominator ≠ 0) :
    ∃ bx ∈ chartAlgebra ℂ genericCoords genericRoot,
      ∃ by_ ∈ chartAlgebra ℂ genericCoords genericRoot,
      (∑ j : Fin 6, ∑ k : Fin type4Q.length, (((type4Q.getD k []).getD (5-j.val) 0 : ℤ) : F) *
        (((genericUnit ^ ((5-j.val : ℕ) : ℤ) : Fˣ) : F) *
          ((fun f : F => genericCoords .t * chartDeriv .t f)^[k.val])
            (chartAmplitude genericCoords genericRoot))) =
        chartDeriv .X bx + chartDeriv .y by_ :=
  divergence_over_prime_field check (chartDeriv .X) (chartDeriv .y) (chartDeriv .t) genericCoords h
    (chartDeriv_coord .X) (chartDeriv_coord .y) (chartDeriv_coord .t)
    (chartDeriv_commute .t .X) (chartDeriv_commute .t .y) genericUnit rfl genericRoot
    generic_root_sq generic_root_ne hp

end P10_A264947.Type4.RationalChart
