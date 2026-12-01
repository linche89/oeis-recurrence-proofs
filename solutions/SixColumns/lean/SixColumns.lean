import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin

/-! The normalized coefficients of a quadratic polynomial and the corresponding
Gaussian moments satisfy the same recurrence on multi-indices of even weight. -/

namespace SixColumns

open Finset Finsupp

/-- Polynomial and functional identities used in the finite Gaussian calculation. -/
structure GaussianSystem where
  ε : ℚ
  Q : ℕ → Polynomial ℚ
  L : Polynomial ℚ →ₗ[ℚ] ℚ
  Q_zero : Q 0 = 1
  Q_next (n : ℕ) : Q (n + 1) = Polynomial.X * Q n +
    Polynomial.C (ε * (n : ℚ)) * Q (n - 1)
  Q_derivative (n : ℕ) : Polynomial.derivative (Q n) = Polynomial.C (n : ℚ) * Q (n - 1)
  L_one : L 1 = 1
  L_ibp (p : Polynomial ℚ) : L (Polynomial.X * p) = L (Polynomial.derivative p)

private lemma L_C_mul (g : GaussianSystem) (a : ℚ) (p : Polynomial ℚ) :
    g.L (Polynomial.C a * p) = a * g.L p := by rw [Polynomial.C_mul', map_smul, smul_eq_mul]

variable (g : GaussianSystem)

private abbrev Degree := Fin 6 →₀ ℕ
private noncomputable abbrev unitDegree (i : Fin 6) : Degree := single i 1

private noncomputable def qprod (d : Degree) : Polynomial ℚ := ∏ j, g.Q (d j)
private noncomputable def moment (d : Degree) : ℚ := g.L (qprod g d)

private lemma qprod_inc (d : Degree) (i : Fin 6) :
    qprod g (d + unitDegree i) = g.Q (d i + 1) * ∏ j ∈ univ.erase i, g.Q (d j) := by
  unfold qprod
  rw [← mul_prod_erase univ _ (mem_univ i)]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  congr 1
  exact prod_congr rfl fun j hj => by simp [unitDegree, single_eq_of_ne (mem_erase.mp hj).1]

private lemma qprod_dec (d : Degree) (i : Fin 6) :
    qprod g (d - unitDegree i) = g.Q (d i - 1) * ∏ j ∈ univ.erase i, g.Q (d j) := by
  unfold qprod
  rw [← mul_prod_erase univ _ (mem_univ i)]
  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
  congr 1
  exact prod_congr rfl fun j hj => by simp [unitDegree, single_eq_of_ne (mem_erase.mp hj).1]

/-- Gaussian integration by parts pairs a distinguished occurrence in column
`i` with each remaining occurrence. A pair within that column has weight `1 + ε`. -/
private lemma moment_inc (d : Degree) (i : Fin 6) :
    moment g (d + unitDegree i) = (∑ j, (d j : ℚ) * moment g (d - unitDegree j)) +
      g.ε * ((d i : ℚ) * moment g (d - unitDegree i)) := by
  have hd : Polynomial.derivative (qprod g d) =
      ∑ j, Polynomial.C (d j : ℚ) * qprod g (d - unitDegree j) := by
    rw [qprod, Polynomial.derivative_prod_finset]
    apply sum_congr rfl
    intro j _
    rw [g.Q_derivative, qprod_dec]
    ring
  have hs : qprod g d = g.Q (d i) * ∏ j ∈ univ.erase i, g.Q (d j) :=
    (Finset.mul_prod_erase _ _ (mem_univ i)).symm
  unfold moment
  rw [qprod_inc, g.Q_next, add_mul, mul_assoc, ← hs, mul_assoc, ← qprod_dec,
    map_add, g.L_ibp, hd, map_sum, L_C_mul]
  simp only [L_C_mul]
  ring

private def weight (d : Degree) : ℕ := ∑ j, d j
private def factorialProduct (d : Degree) : ℚ := ∏ j, ((d j).factorial : ℚ)

private lemma weight_inc (d : Degree) (i : Fin 6) :
    weight (d + unitDegree i) = weight d + 1 := by
  simp [weight, unitDegree, sum_add_distrib, Finsupp.single_apply]

private lemma sub_add_unit (d : Degree) (i : Fin 6) (hi : 0 < d i) :
    d - unitDegree i + unitDegree i = d :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)

private lemma factorialProduct_inc (d : Degree) (i : Fin 6) :
    factorialProduct (d + unitDegree i) = ((d i : ℚ) + 1) * factorialProduct d := by
  unfold factorialProduct
  rw [← Finset.mul_prod_erase univ _ (mem_univ i),
      ← Finset.mul_prod_erase univ (fun j => ((d j).factorial : ℚ)) (mem_univ i)]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by simp [unitDegree, single_eq_of_ne (mem_erase.mp hj).1]

open MvPolynomial

/-- Differentiate a power of the quadratic in a column with positive degree.
Each resulting coefficient has two fewer occurrences and satisfies the induction hypothesis. -/
private lemma coeff_pairing (H : MvPolynomial (Fin 6) ℚ)
    (hH : ∀ i : Fin 6, pderiv i H = (∑ j : Fin 6, X j) + C g.ε * X i)
    (k : ℕ) (d : Degree) (hd : weight d = 2 * k) :
    factorialProduct d * coeff d (H ^ k) = (k.factorial : ℚ) * moment g d := by
  induction k generalizing d with
  | zero =>
    have hz : d = 0 := by
      ext j
      have hle : d j ≤ weight d :=
        single_le_sum (f := fun t => d t) (fun _ _ => Nat.zero_le _) (mem_univ _)
      simpa [hd] using hle
    subst d
    simp [factorialProduct, moment, qprod, g.Q_zero, g.L_one]
  | succ k ih =>
    obtain ⟨i, hi⟩ : ∃ i, 0 < d i := by
      by_contra! hall
      have : weight d = 0 := by simp [weight, fun j => Nat.eq_zero_of_le_zero (hall j)]
      omega
    let b := d - unitDegree i
    have hbi : b + unitDegree i = d := sub_add_unit d i hi
    have hb : weight b = 2 * k + 1 := by
      have ht := weight_inc b i
      rw [hbi] at ht
      omega
    have term (j : Fin 6) : factorialProduct b * coeff b (H ^ k * X j) =
        (k.factorial : ℚ) * ((b j : ℚ) * moment g (b - unitDegree j)) := by
      rw [coeff_mul_X']
      by_cases hj : 0 < b j
      · rw [if_pos (Finsupp.mem_support_iff.mpr hj.ne')]
        let c := b - unitDegree j
        have hc : c + unitDegree j = b := sub_add_unit b j hj
        have hw : weight c = 2 * k := by
          have ht := weight_inc c j
          rw [hc] at ht
          omega
        have hf := factorialProduct_inc c j
        rw [hc] at hf
        have hv : b j = c j + 1 := by
          rw [← hc, Finsupp.add_apply, Finsupp.single_eq_same]
        change factorialProduct b * coeff c (H ^ k) = (k.factorial : ℚ) * ((b j : ℚ) * moment g c)
        rw [hf, mul_assoc, ih c hw, hv]
        push_cast
        ring
      · have hz : b j = 0 := Nat.eq_zero_of_not_pos hj
        simp [Finsupp.mem_support_iff, hz]
    have hp : pderiv i (H ^ (k + 1)) =
        C ((k + 1 : ℕ) : ℚ) * ((∑ j : Fin 6, H ^ k * X j) + C g.ε * (H ^ k * X i)) := by
      rw [pderiv_pow, hH, Nat.add_sub_cancel, mul_assoc, mul_add, Finset.mul_sum]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
      ring
    rw [← hbi, factorialProduct_inc, moment_inc, mul_assoc]
    have he := coeff_pderiv (i := i) (H ^ (k + 1)) b
    calc ((b i : ℚ) + 1) * (factorialProduct b * coeff (b + unitDegree i) (H ^ (k + 1))) =
        factorialProduct b * coeff b (pderiv i (H ^ (k + 1))) := by rw [he]; ring
      _ = _ := by
        rw [hp, coeff_C_mul, coeff_add, coeff_C_mul, coeff_sum, ← mul_assoc, mul_comm (factorialProduct b),
          mul_assoc, mul_add, Finset.mul_sum]
        rw [mul_left_comm (factorialProduct b) g.ε]
        simp only [term, ← Finset.mul_sum, Nat.factorial_succ, Nat.cast_mul]
        ring

/-- The diagonal coefficient of a power of the row polynomial is a sixth Gaussian moment. -/
theorem diagonal (H : MvPolynomial (Fin 6) ℚ)
    (hH : ∀ i : Fin 6, pderiv i H = (∑ j : Fin 6, X j) + C g.ε * X i) (n : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 6 => n)) (H ^ (3 * n)) =
      ((3 * n).factorial : ℚ) / ((n.factorial : ℚ) ^ 6) * g.L (g.Q n ^ 6) := by
  let d : Degree := Finsupp.equivFunOnFinite.symm (fun _ : Fin 6 => n)
  have hd : weight d = 2 * (3 * n) := by simp [weight, d]; omega
  have h := coeff_pairing g H hH (3 * n) d hd
  simp [factorialProduct, moment, qprod, d] at h
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination h

end SixColumns
