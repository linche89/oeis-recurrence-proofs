import P10_A264947.ComponentAssembly
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Complex.Basic

/-! A rational linear retraction transports complex period recurrences to
rational sequences while preserving the rational sum of their components. -/
namespace P10_A264947.Actual41
open Finset

noncomputable def rationalPart : ℂ →ₗ[ℚ] ℚ := (Algebra.linearMap ℚ ℂ).leftInverse

@[simp] theorem rationalPart_rat (x : ℚ) : rationalPart (x : ℂ) = x := by
  exact LinearMap.leftInverse_apply_of_inj (f := Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective) x

@[simp] theorem rationalPart_nat (x : ℕ) : rationalPart (x : ℂ) = (x : ℚ) := by
  simpa only [Rat.cast_natCast] using rationalPart_rat (x:ℚ)

/-- The ray condition for a complex-valued period and the given integer row operator. -/
def SatisfiesComplex (op : List (List ℤ)) (u : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → (∑ j ∈ range op.length, (evalRow (op.getD j []) n : ℚ) • u (n+j)) = 0

theorem rationalPart_satisfies {op : List (List ℤ)} {c : ℕ → ℂ}
    (h : SatisfiesComplex op c) : Ore.Satisfies op (fun n => rationalPart (c n)) := by
  intro n hn
  have he := congrArg rationalPart (h n hn)
  simpa only [map_sum,map_smul, smul_eq_mul, map_zero] using he

/-- The complex periods of the paper suffice for the scalar order-41 theorem.
A single rational-linear functional preserves the sum and every recurrence. -/
theorem countRecurrence_of_complex_components (c4 c31 c22 c211 c1111 : ℕ → ℂ)
    (hsum : ∀ k : ℕ, 4 ≤ k → (a k : ℂ) = c4 k+c31 k+c22 k+c211 k+c1111 k)
    (h4 : SatisfiesComplex Checks.rec4 c4) (h31 : SatisfiesComplex compact31 c31)
    (h22 : SatisfiesComplex Checks.rec22 c22) (h211 : SatisfiesComplex compact211 c211)
    (h1111 : SatisfiesComplex Checks.rec1111 c1111) : CountRecurrence := by
  refine countRecurrence_of_spectral_components (fun n => rationalPart (c4 n)) (fun n => rationalPart (c31 n))
    (fun n => rationalPart (c22 n)) (fun n => rationalPart (c211 n)) (fun n => rationalPart (c1111 n)) ?_
    (rationalPart_satisfies h4) (rationalPart_satisfies h31) (rationalPart_satisfies h22)
    (rationalPart_satisfies h211) (rationalPart_satisfies h1111)
  intro k hk
  simpa only [rationalPart_nat,map_add] using congrArg rationalPart (hsum k hk)

end P10_A264947.Actual41
