import P09_A215562.Walk
import P09_A215562.Excursion
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib

namespace P09

open PowerSeries Finset

abbrev WalkWeights := MvPolynomial (Fin 4) ℚ

/-- Each length coefficient is the four-variable polynomial of admissible
walks ending at the given height. -/
noncomputable def heightSeries (h : ℤ) : PowerSeries WalkWeights :=
  mk fun L => MvPolynomial.map (Nat.castRingHom ℚ) (kernelLayer L h)

noncomputable def markedStep (v : Fin 4) : PowerSeries WalkWeights := X*C (MvPolynomial.X v)

/-- The diagonal of the excursion series is the original ballot-word count. -/
theorem a_eq_marked_diagonal (n : ℕ) :
    (a n : ℚ) = MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n))
      (coeff (4*n) (heightSeries 0)) := by
  rw [a_eq_kernelCoeff]
  simp [heightSeries, MvPolynomial.coeff_map]

private lemma series_neg (h : ℤ) (hh : h < 0) : heightSeries h = 0 := by
  ext L
  simp [heightSeries, kernelLayer, WeightedWalk.layer_neg _ _ _ _ hh]

private lemma height_rec (h : ℤ) (hh : 0 ≤ h) :
    heightSeries h = (if h=0 then 1 else 0) + markedStep 0*heightSeries (h-3) +
      markedStep 1*heightSeries (h-1) + markedStep 2*heightSeries (h+1) + markedStep 3*heightSeries (h+3) := by
  have hsum : heightSeries h = (if h = 0 then 1 else 0) +
      ∑ i, markedStep i * heightSeries (h-stepHeight i) := by
    ext k
    cases k with
    | zero =>
      by_cases he : h = 0 <;>
        simp [heightSeries, kernelLayer, WeightedWalk.layer, markedStep, mul_assoc, he]
    | succ k =>
      simp only [heightSeries, coeff_mk, kernelLayer, WeightedWalk.layer, if_neg hh.not_gt,
        map_sum, map_mul, MvPolynomial.map_X, map_add, markedStep, mul_assoc, coeff_succ_X_mul, coeff_C_mul]
      split_ifs <;> simp [mul_comm]
  rw [hsum]
  simp [Fin.sum_univ_succ, stepHeight]
  ring

private theorem series_vieta :
    let a := markedStep 1; let b := markedStep 0; let c := markedStep 2; let d := markedStep 3
    let E := heightSeries 0; let Y := c*E+d*heightSeries 2; let T := d*heightSeries 1
    let S := b*E; let Q := S*Y; let P := a*E+Q*Y+S*T; let q := b*d*E^2
    b*E*Y^2 = (1-q)*P-a*E ∧ d*E*P^2 = (1-q)*Y-c*E ∧ (1+q)*P*Y = E-1-q ∧
    ∀ u : PowerSeries WalkWeights, (u^3-(a*u^4+b*u^6+c*u^2+d))*E =
      (u^3-Y*u^2-T*u-d*E)*(1-P*u-Q*u^2-S*u^3) := by
  apply WalkKernel.factor_and_vieta (F := fun h => heightSeries h)
  · simpa [markedStep, series_neg (-3) (by decide), series_neg (-1) (by decide)] using height_rec 0 (by decide)
  · simpa [markedStep, series_neg (-2) (by decide)] using height_rec 1 (by decide)
  · simpa [markedStep, series_neg (-1) (by decide)] using height_rec 2 (by decide)
  · intro h
    have e := height_rec ((h:ℤ)+3) (by omega)
    push_cast
    simpa [markedStep, show (h:ℤ)+3 ≠ 0 by omega, show (h:ℤ)+3-1 = (h:ℤ)+2 by omega, add_assoc] using e

/-- The two boundary cubics factor the actual length-marked path kernel,
as an identity of polynomials in the terminal-height variable. -/
theorem height_kernel_factors :
    let a := markedStep 1; let b := markedStep 0; let c := markedStep 2; let d := markedStep 3
    let E := heightSeries 0; let Y := c*E+d*heightSeries 2; let T := d*heightSeries 1
    let S := b*E; let Q := S*Y; let P := a*E+Q*Y+S*T
    let U : Polynomial (PowerSeries WalkWeights) := Polynomial.X
    (U^3-(Polynomial.C a*U^4+Polynomial.C b*U^6+Polynomial.C c*U^2+Polynomial.C d))*Polynomial.C E =
      (U^3-Polynomial.C Y*U^2-Polynomial.C T*U-Polynomial.C (d*E))*
      (1-Polynomial.C P*U-Polynomial.C Q*U^2-Polynomial.C S*U^3) := by
  let : Infinite (PowerSeries WalkWeights) := Infinite.of_injective _ (C_injective (R := WalkWeights))
  apply Polynomial.funext
  intro u
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  exact series_vieta.2.2.2 u

/-- The single algebraic equation for the excursion series of the OEIS count. -/
theorem height_excursion_equation :
    let a := markedStep 1; let b := markedStep 0; let c := markedStep 2; let d := markedStep 3
    let E := heightSeries 0
    WalkKernel.excursionPolynomial E (a*c*E^2) (b*d*E^2) ((a^3*d+b*c^3)*E^4) = 0 := by
  have e : constantCoeff (heightSeries 0) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [heightSeries, kernelLayer, WeightedWalk.layer]
  have hE : heightSeries 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at e
    exact zero_ne_one e
  have hn (i : Fin 4) : markedStep i ≠ 0 := by
    apply mul_ne_zero PowerSeries.X_ne_zero
    simpa using (C_injective (R := WalkWeights)).ne (MvPolynomial.X_ne_zero i)
  exact WalkKernel.eliminate _ _ _ _ _ _ _ (mul_ne_zero (mul_ne_zero (hn 0) (hn 3)) (pow_ne_zero _ hE))
    series_vieta.1 series_vieta.2.1 series_vieta.2.2.1

end P09
