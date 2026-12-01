import P10_A264947.RowSpectrum
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Pi

/-! Haar extraction of the balanced four-color coefficient on the three-dimensional torus. -/

namespace P10_A264947
open MeasureTheory Finset RowSpectrum

abbrev Phase := Fin 3 → AddCircle (1:ℝ)

noncomputable def torusMeasure : Measure Phase := Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle)

instance : IsProbabilityMeasure torusMeasure := by unfold torusMeasure; infer_instance

/-- Three independent characters and the inverse product give a determinant-one
diagonal specialization. The base point can include arbitrary complex radii and phases. -/
noncomputable def torusWeights (r : Fin 4 → ℂ) (θ : Phase) : Fin 4 → ℂ :=
  Fin.snoc (fun i => r i.castSucc * fourier 1 (θ i))
    (r (Fin.last 3) * ∏ j, fourier (-1) (θ j))

theorem continuous_torusWeights (r : Fin 4 → ℂ) : Continuous (torusWeights r) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [torusWeights, Fin.snoc_last]
    exact continuous_const.mul (continuous_finsetProd _ (fun j _ =>
      (fourier (-1)).continuous.comp (continuous_apply j)))
  · simp only [torusWeights, Fin.snoc_castSucc]
    exact continuous_const.mul ((fourier 1).continuous.comp (continuous_apply j))

private theorem fourier_pow (j : ℤ) (m : ℕ) (t : AddCircle (1:ℝ)) :
    (fourier j t)^m = fourier ((m:ℤ)*j) t := by
  induction m with
  | zero => simp only [pow_zero, Int.natCast_zero, zero_mul, fourier_zero]
  | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, fourier_add]

private theorem monoPhase (r : Fin 4 → ℂ) (θ : Phase) (e : ColorContent) :
    (∏ i, torusWeights r θ i ^ e i) = (∏ i, r i^e i) *
      ∏ j : Fin 3, fourier ((e j.castSucc:ℤ)-e (Fin.last 3)) (θ j) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i => r i^e i)]
  simp only [torusWeights, Fin.snoc_castSucc, Fin.snoc_last, mul_pow, prod_mul_distrib, ← prod_pow]
  have h (j : Fin 3) : (fourier 1 (θ j))^(e j.castSucc) * (fourier (-1) (θ j))^(e (Fin.last 3)) =
      fourier ((e j.castSucc:ℤ)-e (Fin.last 3)) (θ j) := by
    rw [fourier_pow, fourier_pow, ← fourier_add, mul_one, mul_neg_one, sub_eq_add_neg]
  simp_rw [← h]
  rw [prod_mul_distrib]
  ring

theorem prod_torusWeights (r : Fin 4 → ℂ) (hr : ∏ i, r i = 1) (θ : Phase) :
    ∏ i, torusWeights r θ i = 1 := by
  simpa only [pow_one, Int.natCast_one, sub_self, fourier_zero, prod_const_one, mul_one, hr] using
    monoPhase r θ (fun _ => 1)

private theorem character_integral (z : ℤ) :
    (∫ t : AddCircle (1:ℝ), fourier z t ∂AddCircle.haarAddCircle) = if z=0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1:ℝ)) z) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at h
  by_cases hz : z=0
  · subst z; simp
  · simpa [Pi.single_eq_of_ne (Ne.symm hz), hz] using h

private theorem row_total {n : ℕ} (w : Fin n → Fin 4) : ∑ i, rowContent w i = n := by
  classical
  simp only [rowContent, card_filter]
  rw [sum_comm]
  simp

private theorem unit_integral (r : Fin 4 → ℂ) (hr : ∏ i, r i = 1) (n : ℕ)
    (e : ColorContent) (hd : ∑ i, e i = 4*n) :
    (∫ θ, evaluate (torusWeights r θ) (AddMonoidAlgebra.single e 1) ∂torusMeasure) =
      if e=(fun _ => n) then (1:ℂ) else 0 := by
  simp only [evaluate_single, Nat.cast_one, one_mul, monoPhase, integral_const_mul, torusMeasure]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ))))
    (fun (j : Fin 3) (t : AddCircle (1:ℝ)) => fourier ((e j.castSucc:ℤ)-e (Fin.last 3)) t)]
  simp_rw [character_integral]
  by_cases hb : e = (fun _ => n)
  · subst e
    simp [prod_pow, hr]
  · have hbad : ∃ j : Fin 3, e j.castSucc ≠ e (Fin.last 3) := by
      by_contra! h
      have hall (i : Fin 4) : e i = e (Fin.last 3) := Fin.lastCases rfl h i
      have hlast : e (Fin.last 3)=n := by
        simp_rw [hall] at hd
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
        omega
      exact hb (funext (fun i => (hall i).trans hlast))
    obtain ⟨j,hj⟩ := hbad
    rw [if_neg hb, prod_eq_zero (mem_univ j), mul_zero]
    exact if_neg (sub_ne_zero.mpr (by exact_mod_cast hj))

private theorem single_integrable (r : Fin 4 → ℂ) (e : ColorContent) :
    Integrable (fun θ => evaluate (torusWeights r θ) (AddMonoidAlgebra.single e 1)) torusMeasure := by
  simp only [evaluate_single, Nat.cast_one, one_mul, monoPhase]
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply continuous_const.mul
  exact continuous_finsetProd _ (fun j _ => (fourier ((e j.castSucc:ℤ)-e (Fin.last 3))).continuous.comp
    (continuous_apply j))

/-- The normalized Haar average of the fourth power of the proper-row polynomial
equals the labelled balanced count, for every base point with product one. -/
theorem torus_average (n : ℕ) (hn : 0 < n) (r : Fin 4 → ℂ) (hr : ∏ i, r i = 1) :
    (∫ θ, evaluate (torusWeights r θ) ((rowPolynomial n)^4) ∂torusMeasure) = 24*(a n:ℂ) := by
  classical
  let rows := (univ : Finset (Fin n → Fin 4)).filter RowProper
  let arrays := Fintype.piFinset (fun _ : Fin 4 => rows)
  let content (w : Fin 4 → Fin n → Fin 4) := ∑ i, rowContent (w i)
  have hexp : (rowPolynomial n)^4 =
      ∑ w ∈ arrays, AddMonoidAlgebra.single (content w) (1:ℕ) := by
    rw [rowPolynomial, sum_pow']
    simp [arrays, rows, content, AddMonoidAlgebra.prod_single]
  have hdeg (w : Fin 4 → Fin n → Fin 4) : ∑ i, content w i = 4*n := by
    simp only [content, Finset.sum_apply]
    rw [sum_comm]
    simp [row_total]
  have h : (∫ θ, evaluate (torusWeights r θ) ((rowPolynomial n)^4) ∂torusMeasure) =
      (((rowPolynomial n)^4).coeff (fun _ => n) : ℂ) := by
    rw [hexp]
    simp only [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Nat.cast_sum]
    rw [integral_finsetSum arrays (fun w _ => single_integrable r (content w))]
    apply sum_congr rfl
    intro w _
    rw [unit_integral r hr n (content w) (hdeg w)]
    split_ifs <;> norm_num
  rw [h, four_rows_eq_count n hn]
  push_cast
  rfl

theorem torus_average_fourth (n : ℕ) (hn : 0 < n) (r : Fin 4 → ℂ) (hr : ∏ i, r i = 1) :
    (∫ θ, (evaluate (torusWeights r θ) (rowPolynomial n))^4 ∂torusMeasure) = 24*(a n:ℂ) := by
  simpa only [map_pow] using torus_average n hn r hr

end P10_A264947
