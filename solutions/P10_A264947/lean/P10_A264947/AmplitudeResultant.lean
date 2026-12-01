import P10_A264947.Type4Chart
import Mathlib.LinearAlgebra.Vandermonde

namespace P10_A264947.RegularSpectrum
open Matrix RowSpectrum Finset

/-- Matrix of multiplication by p′ in the basis 1,u,u²,u³ modulo the quartic p. -/
private def derivativeMatrix (e f : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![
  -2*f, 12, 0, 6*e;
  -2*e, 6*f, 12, 4*e*f;
  0, 2*e, 6*f, 2*e^2+12;
  4, 0, 2*e, 6*f]

private theorem derivative_det (e f : ℂ) : (derivativeMatrix e f).det = disc e f := by
  rw [Matrix.det_succ_row_zero]
  simp +decide [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,derivativeMatrix, disc]
  ring!

private theorem product_rootDen (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w) (hn : e4 w=1) :
    (∏ i, rootDen l i) = disc (e2 w) (e3 w) := by
  have hmat : vandermonde l * derivativeMatrix (e2 w) (e3 w) =
      diagonal (rootDen l) * vandermonde l := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_four, rootDen_derivative w l hl hr i]
    have h := hr i
    rw [hn,mul_one] at h
    fin_cases j
    · change (l i)^0*(-2*e3 w)+(l i)^1*(-2*e2 w)+(l i)^2*0+(l i)^3*4 =
        (4*l i^3-2*e2 w*l i-2*e3 w)*(l i)^0
      ring
    · change (l i)^0*12+(l i)^1*(6*e3 w)+(l i)^2*(2*e2 w)+(l i)^3*0 =
        (4*l i^3-2*e2 w*l i-2*e3 w)*(l i)^1
      linear_combination -4*h
    · change (l i)^0*0+(l i)^1*12+(l i)^2*(6*e3 w)+(l i)^3*(2*e2 w) =
        (4*l i^3-2*e2 w*l i-2*e3 w)*(l i)^2
      linear_combination -4*l i*h
    · change (l i)^0*(6*e2 w)+(l i)^1*(4*e2 w*e3 w)+(l i)^2*(2*e2 w^2+12)+(l i)^3*(6*e3 w) =
        (4*l i^3-2*e2 w*l i-2*e3 w)*(l i)^3
      linear_combination -(4*l i^2+2*e2 w)*h
  have h := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, derivative_det, mul_comm _ (vandermonde l).det] at h
  exact (mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hl) h).symm

private theorem prod_plus (w : Fin 4 → ℂ) (z : ℂ) :
    (∏ i, (z+w i)) = z^4+e1 w*z^3+e2 w*z^2+e3 w*z+e4 w := by
  change _ = z^4+(w 0+w 1+w 2+w 3)*z^3+_+_+_
  simp only [Fin.prod_univ_four,e2,e3,e4]
  ring

private theorem at_color (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w) (i : Fin 4) :
    (∏ j, (l j+w i)) = w i * rootDen w i := by
  have h := congrArg (Polynomial.eval (-w i)) (root_poly w l hl hr)
  simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_prod] at h
  have hs : (∏ j, (l j+w i)) = ∏ j, (-w i-l j) := by rw [Fin.prod_univ_four, Fin.prod_univ_four]; ring
  rw [hs,← h]
  fin_cases i <;> norm_num [rootDen,e2,e3,e4] <;> ring!

/-- Product of the partial-fraction amplitudes on the normalized regular locus,
as used for the 211 and 1111 charts. -/
theorem amplitude_product (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w) (hn : e4 w=1) :
    (∏ i, amplitude w l i) = -(Type4Chart.colorVand w)^2 / (3*disc (e2 w) (e3 w)) := by
  have hN (i : Fin 4) : e1 w*l i^3+2*e2 w*l i^2+3*e3 w*l i+4*e4 w = ∏ j, (l i+w j) := by
    rw [prod_plus, hr i]
    ring
  have hC : (∏ j, rootDen w j) = (Type4Chart.colorVand w)^2 := by
    norm_num [Fin.prod_univ_four, Type4Chart.colorVand,rootDen]
    ring!
  have hw : ∏ i,w i = 1 := by simpa only [Fin.prod_univ_four,e4] using hn
  simp only [amplitude,modes,prod_div_distrib]
  simp_rw [hN]
  rw [prod_comm, root_product w l hl hr, hn, mul_one, product_rootDen w l hl hr hn]
  simp only [at_color w l hl hr, prod_mul_distrib, hw, hC, one_mul]
  by_cases hd : disc (e2 w) (e3 w) = 0
  · simp [hd]
  · field_simp

end P10_A264947.RegularSpectrum
