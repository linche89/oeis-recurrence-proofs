import P08_A215570.WalkLayers
import P08_A215570.Excursion
import P08_A215570.Lagrange

namespace P08
open PowerSeries Finset

abbrev WalkWeights := MvPolynomial (Fin 4) ℚ

/-- The coefficient of length L is the polynomial in the four letter weights
counting the nonnegative walks that end at height h. -/
noncomputable def heightSeries (h : ℤ) : PowerSeries WalkWeights :=
  PowerSeries.mk fun L => MvPolynomial.map (Nat.castRingHom ℚ) (fourStepLayer L h)

private noncomputable def zstep (v : Fin 4) : PowerSeries WalkWeights :=
  X * C (MvPolynomial.X v)

private theorem heightSeries_neg (h : ℤ) (hh : h < 0) : heightSeries h = 0 := by
  ext k
  simp [heightSeries, fourStepLayer_neg _ _ hh]

private theorem heightSeries_add_step (h : ℤ) (hh : 0 ≤ h) :
    heightSeries h = (if h = 0 then 1 else 0) +
        ∑ i : Fin 4, zstep i * heightSeries (h-step4 i) := by
  ext k
  cases k with
  | zero =>
    by_cases he : h = 0 <;>
      simp [heightSeries, fourStepLayer_zero, zstep, mul_assoc, he]
  | succ k =>
    simp only [heightSeries, PowerSeries.coeff_mk, fourStepLayer_succ _ _ hh, map_sum, map_mul,
      MvPolynomial.map_X, map_add, zstep, mul_assoc, coeff_succ_X_mul, coeff_C_mul]
    split_ifs <;> simp [mul_comm]

private lemma z_four (h : ℤ) (hh : 0 ≤ h) :
    heightSeries h = (if h=0 then 1 else 0) + zstep 0*heightSeries (h-2) +
      zstep 1*heightSeries (h-1) + zstep 2*heightSeries (h+1) + zstep 3*heightSeries (h+2) := by
  nth_rw 1 [heightSeries_add_step h hh]
  simp [Fin.sum_univ_succ, step4]
  ring

private theorem marked_equation :
    let a := zstep 0; let b := zstep 1; let c := zstep 2; let d := zstep 3
    let E := heightSeries 0
    (1-E+a*d*E^2)*(1-a*d*E^2)^2+b*c*E^2*(1+a*d*E^2)+(a*c^2+d*b^2)*E^3=0 := by
  apply WalkKernel.excursion_equation (F := fun n => heightSeries n)
  · simpa [heightSeries_neg (-2) (by decide), heightSeries_neg (-1) (by decide), zstep] using z_four 0 (by decide)
  · simpa [heightSeries_neg (-1) (by decide), zstep] using z_four 1 (by decide)
  · intro h
    have e := z_four ((h:ℤ)+2) (by omega)
    push_cast
    simpa [zstep, show (h:ℤ)+2 ≠ 0 by omega,
      show (h:ℤ)+2-1 = (h:ℤ)+1 by omega, add_assoc] using e

/-- Lagrange inversion, specialized to the actual height-zero, four-step path
enumerator and its factored generating series. -/
theorem height_zero_lagrange (L : ℕ) :
    ((L : WalkWeights)+1) * MvPolynomial.map (Nat.castRingHom ℚ) (fourStepLayer L 0) =
      coeff L ((WalkKernel.phi (MvPolynomial.X 0 : WalkWeights) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3)) ^ (L+1)) := by
  let G := WalkKernel.phi (MvPolynomial.X 0 : WalkWeights) (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3)
  let E := heightSeries 0
  have he : G.subst (X*E) = E := WalkKernel.phi_subst _ _ _ _ _ marked_equation
  have v := lagrange_coeff G (X*E) (WalkKernel.phi_const _ _ _ _) (by rw [he]) L
  simpa only [coeff_succ_X_mul, E, heightSeries, coeff_mk, G] using v

end P08
