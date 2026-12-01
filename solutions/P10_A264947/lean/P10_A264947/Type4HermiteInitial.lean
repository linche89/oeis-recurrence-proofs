import P10_A264947.Type4Amplitude
import P10_A264947.Type4Hermite

namespace P10_A264947.Type4.Hermite
open Grid Finset

private theorem scaled_coefficients {F : Type*} [Field F] [CharZero F]
    (x c : F) (d : ℕ → F) (hd : d 4 ≠ 0) :
    let A := d 1+2*d 2*x+3*d 3*x^2
    24*(d 4)^2*(c^4+4*c^3*x+6*c^2*x^2)-24*d 4*c*A-
      d 4*(8*d 0+12*d 1*x+16*d 2*x^2)+5*d 3*A =
        24*(d 4)^2*(∑ i : Fin 3, reducedCoefficients c d i*x^i.val) := by
  rw [Fin.sum_univ_three]
  simp [reducedCoefficients, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  field_simp [hd]; ring

theorem poleProduct_eval {F : Type*} [CommRing F] (v : Axis → F) :
    poleProduct.eval v = hermitePoleProduct (v .y) (v .t) := by
  simp [poleProduct, hermitePoleProduct]
  simp only [eval_expr_nat v 1, eval_expr_nat v 3, eval_expr_nat v 4, eval_expr_nat v 8, eval_expr_nat v 12, eval_expr_nat v 18, eval_expr_nat v 27, eval_expr_nat v 30, eval_expr_nat v 36, eval_expr_nat v 54, Nat.cast_ofNat, Nat.cast_one]

theorem raw_den_eval {F : Type*} [Field F] (v : Axis → F) :
    raw.den.eval v = 24*(chartCoeff v 4)^2*(amplitudeDenominator (v .y) (v .t))^3 := by
  simp [raw, chartCoeff, amplitudeDenominator]
  simp only [eval_expr_nat v 1, eval_expr_nat v 2, eval_expr_nat v 3, eval_expr_nat v 24,
    Nat.cast_ofNat, Nat.cast_one]

/-- The numerator used by the Hermite checker is precisely the quadratic
representative obtained from the original elliptic amplitude. -/
theorem raw_value {F : Type*} [Field F] [CharZero F] (v : Axis → F)
    (hd : chartCoeff v 4 ≠ 0) (hH : amplitudeDenominator (v .y) (v .t) ≠ 0) :
    raw.value v = reducedAmplitude (v .X) (2-v .y-2*v .t) (chartCoeff v) /
      amplitudeDenominator (v .y) (v .t)^3 := by
  let x := v .X
  let c := 2-v .y-2*v .t
  let d := chartCoeff v
  let H := amplitudeDenominator (v .y) (v .t)
  let A := d 1+2*d 2*x+3*d 3*x^2
  have hn : raw.num.eval v = 24*d 4^2*(c^4+4*c^3*x+6*c^2*x^2) -
      24*d 4*c*A-d 4*(8*d 0+12*d 1*x+16*d 2*x^2)+5*d 3*A := by
    simp [raw, x,c,d,A,chartCoeff]
    simp only [eval_expr_nat v 2, eval_expr_nat v 3, eval_expr_nat v 4, eval_expr_nat v 5, eval_expr_nat v 6, eval_expr_nat v 8, eval_expr_nat v 12, eval_expr_nat v 16, eval_expr_nat v 24, Nat.cast_ofNat, Nat.cast_one]
  have hden : raw.den.eval v = 24*d 4^2*H^3 := raw_den_eval v
  have he := scaled_coefficients x c d hd
  rw [Fraction.value, hn, hden, he, ← reducedCoefficients_spec x c d hd]
  have h' : d 4 ≠ 0 := hd
  change _ = reducedAmplitude x c d/H^3
  field_simp [h', show H ≠ 0 from hH]

end P10_A264947.Type4.Hermite
