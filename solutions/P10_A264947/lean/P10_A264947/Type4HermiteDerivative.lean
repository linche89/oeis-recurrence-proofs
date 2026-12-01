import P10_A264947.Type4Hermite
import P10_A264947.Type4HermiteCalculus

/-! # Differentiating the rational representative of a Hermite form

The coefficients of the three elliptic basis elements have common denominator
d G^p. The connection rows contribute their weighted X-primitives. Clearing
their denominators gives exactly the numerator stored in `covariant`.
-/

namespace P10_A264947.Type4.Hermite
open Grid Finset

variable {F : Type*} [Field F] [Algebra ℚ F] [CharZero F]

/-- The X-primitive produced when the three elliptic basis elements are differentiated. -/
def exactPrimitive (a : Fin 2) (f : Form) (v : Axis → F) (s : F) : F :=
  ∑ i : Fin 3, ((f.coeffs i).eval v / (f.den.eval v * poleProduct.eval v ^ f.pole)) *
    ((connection a i).primitive.eval v / (connection a i).denominator.eval v / s)

private theorem quotient_rule (D : Derivation ℚ F F) (N d G W C : F) (p : ℕ)
    (hd : d ≠ 0) (hG : G ≠ 0) (hW : W ≠ 0) :
    D (N / (d*G^p)) + C / ((d*G^p)*(W*G)) =
      (W*G*(D N*d-N*D d) - W*(p:F)*N*d*D G + d*C) /
        (W*d^2*G^(p+1)) := by
  rw [Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [nsmul_eq_mul, smul_eq_mul]
  cases p with
  | zero =>
    simp only [pow_zero, pow_one, mul_one, Nat.cast_zero, mul_zero, zero_mul,
      zero_add, sub_zero]
    field_simp [hd,hG,hW]
  | succ k =>
    simp only [Nat.cast_succ, Nat.add_one_sub_one, pow_succ]
    field_simp [hd,hG,hW]
    ring

theorem covariant_derivative (a : Fin 2) (f : Form) (v : Axis → F) (Dx Du : Derivation ℚ F F)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j) = if j = direction a then 1 else 0)
    (s : F) (hs : s^2 = delta.eval v) (hne : s ≠ 0)
    (hden : ∀ i, (connection a i).denominator.eval v ≠ 0)
    (hd : f.den.eval v ≠ 0) (hG : poleProduct.eval v ≠ 0) (hW : (commonScale a).eval v ≠ 0)
    (hxCoeff : ∀ i, Dx ((f.coeffs i).eval v) = 0)
    (hxDen : Dx (f.den.eval v) = 0) (hxG : Dx (poleProduct.eval v) = 0) :
    Du (f.fraction.value v / s) = (covariant a f).value v / s + Dx (exactPrimitive a f v s) := by
  let N := f.pack.eval v
  let d := f.den.eval v
  let G := poleProduct.eval v
  let W := (commonScale a).eval v
  let b i := (f.coeffs i).eval v
  let A i := b i / (d*G^f.pole)
  let C := ∑ i : Fin 3, b i * (connectionNum a i).eval v
  have hrowX : ∀ i, Dx (A i) = 0 := by
    intro i
    simp [A,b,d,G,Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,hxCoeff,hxDen,hxG]
  have hpack : N = ∑ i : Fin 3, b i * v .X ^ i.val := by
    rw [Fin.sum_univ_three]
    change b 0 + v .X*(b 1+v .X*b 2) = b 0 * v .X^0 + b 1 * v .X^1 + b 2 * v .X^2
    ring
  have hfrac : f.fraction.value v = ∑ i : Fin 3, A i * v .X^i.val := by
    change N/(d*G^f.pole) = _
    rw [hpack, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    dsimp only [A]
    ring
  have hux : Du (v .X) = 0 := by rw [hu]; simp [direction]; split <;> decide
  have hfirst : (∑ i : Fin 3, Du (A i) * v .X ^ i.val) = Du (f.fraction.value v) := by
    rw [hfrac, map_sum]
    apply sum_congr rfl
    intro i _
    simp [Derivation.leibniz,Derivation.leibniz_pow,hux,smul_eq_mul,mul_comm]
  have hratio (i : Fin 3) :
      (connection a i).numerator.eval v / (connection a i).denominator.eval v =
        (connectionNum a i).eval v / (W*G) := by
    apply (div_eq_div_iff (hden i) (mul_ne_zero hW hG)).mpr
    change _ * ((commonScale a).eval v * poleProduct.eval v) =
      ((rowScale a i).eval v * (connection a i).numerator.eval v) * _
    rw [← connection_scale v a i]
    ring
  have hsecond : (∑ i : Fin 3, A i *
      ((connection a i).numerator.eval v / (connection a i).denominator.eval v)) =
        C/((d*G^f.pole)*(W*G)) := by
    dsimp only [C]
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro i _
    rw [hratio]
    dsimp only [A]
    ring
  have hcov : (covariant a f).value v =
      (W*G*(Du N*d-N*Du d) - W*(f.pole:F)*N*d*Du G + d*C) /
        (W*d^2*G^(f.pole+1)) := by
    dsimp only [C]
    rw [Fin.sum_univ_three]
    change
      (W*G*((f.pack.differentiate (direction a)).eval v*d+
        -(N*(f.den.differentiate (direction a)).eval v)) +
        -(W*((f.pole:ℤ):F)*N*d*(poleProduct.differentiate (direction a)).eval v) +
        d*(b 0 * (connectionNum a 0).eval v + b 1 * (connectionNum a 1).eval v +
          b 2 * (connectionNum a 2).eval v)) / _ = _
    simp only [← Expr.deriv_eval Du v _ hu, Int.cast_natCast, sub_eq_add_neg]
    rfl
  have hrow := hermite_row_derivative a v Dx Du hx hu s hs hne hden A hrowX
  rw [← hfrac, sum_add_distrib, hfirst, hsecond] at hrow
  change Du (f.fraction.value v / s) =
    (Du (N/(d*G^f.pole)) + C/((d*G^f.pole)*(W*G))) / s + Dx (exactPrimitive a f v s) at hrow
  rw [quotient_rule Du N d G W C f.pole hd hG hW, ← hcov] at hrow
  exact hrow

end P10_A264947.Type4.Hermite
