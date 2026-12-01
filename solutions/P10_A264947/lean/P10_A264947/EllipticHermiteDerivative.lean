import P10_A264947.EllipticHermite
import Mathlib.Algebra.BigOperators.Field

namespace P10_A264947.Elliptic.Connection
open Grid Type211.Hermite Finset

variable {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]

def exactPrimitive (m : Connection) (a : Fin 2) (f : Form) (v : Axis → R) (s : R) : R :=
  ∑ i : Fin 3, (f.coeffs i).eval v/(f.den.eval v*m.pole.eval v^f.pole) *
    ((m.primitive a i).eval v / (m.den a).eval v / s)

theorem form_derivative (m : Connection) (cert : m.Checks) (a : Fin 2) (f : Form) (v : Axis → R) (Dx Du : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j) = if j = direction a then 1 else 0)
    (s : R) (d : ℤ) (hs : (d:R)*s^2 = m.delta.eval v) (hd0 : (d:R)≠0) (hne : s ≠ 0)
    (hw : (m.scale a).eval v ≠ 0) (hG : m.pole.eval v ≠ 0)
    (hc : ∀ i, Dx ((f.coeffs i).eval v)=0)
    (hd : Dx (f.den.eval v)=0) (hg : Dx (m.pole.eval v)=0) :
    Du (m.value f v / s) =
      (Du (m.value f v) + (m.matRow a f).eval v /
        ((f.den.eval v*m.pole.eval v^f.pole)*(m.den a).eval v))/s +
      Dx (m.exactPrimitive a f v s) := by
  let x := v Axis.X
  let b (i : Fin 3) := (f.coeffs i).eval v
  let A (i : Fin 3) := b i/(f.den.eval v*m.pole.eval v^f.pole)
  let M (i : Fin 3) := (m.numerator a i).eval v / (m.den a).eval v
  let P (i : Fin 3) := (m.primitive a i).eval v / (m.den a).eval v / s
  have hA (i : Fin 3) : Dx (A i)=0 := by
    simp [A,b,Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,hc,hd,hg]
  have hb (i : Fin 3) : Du (x^i.val/s) = M i / s + Dx (P i) :=
    m.exact cert a i v Dx Du hx hu s d hs hd0 hne (mul_ne_zero hw hG)
  have hux : Du x=0 := by
    dsimp only [x]
    rw [hu]
    by_cases ha : a=0 <;> simp [direction,ha]
  have hpack : f.pack.eval v = ∑ i : Fin 3, b i * x^i.val := by
    rw [Fin.sum_univ_three]
    change b 0+x*(b 1+x*b 2) = b 0*x^0+b 1*x^1+b 2*x^2
    ring
  have hf : m.value f v = ∑ i : Fin 3, A i * x^i.val := by
    rw [value,hpack,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    dsimp only [A]
    ring
  have hfirst : (∑ i : Fin 3, Du (A i)*x^i.val) = Du (m.value f v) := by
    rw [hf,map_sum]
    apply sum_congr rfl
    intro i _
    simp [Derivation.leibniz,Derivation.leibniz_pow,hux,smul_eq_mul,mul_comm]
  have hsecond : (∑ i : Fin 3, A i*M i) = (m.matRow a f).eval v /
      ((f.den.eval v*m.pole.eval v^f.pole)*(m.den a).eval v) := by
    rw [Fin.sum_univ_three]
    simp only [A,M,matRow,eval_add,eval_mul,b]
    ring
  change _ = _ + Dx (∑ i : Fin 3, A i*P i)
  calc
    _ = ∑ i : Fin 3, Du (A i*(x^i.val/s)) := by
      rw [hf]; simp only [Finset.sum_div,mul_div_assoc,map_sum]
    _ = ∑ i : Fin 3, ((Du (A i)*x^i.val+A i*M i)/s+Dx (A i*P i)) := by
      apply sum_congr rfl
      intro i _
      simp only [Derivation.leibniz,smul_eq_mul,hb,hA,mul_zero,add_zero]
      ring
    _ = _ := by rw [sum_add_distrib,← Finset.sum_div,sum_add_distrib,hfirst,hsecond,map_sum]

omit [CharZero R] in
private theorem quotient_rule (D : Derivation ℚ R R) (N d G W C : R) (p : ℕ)
    (hd : d ≠ 0) (hG : G ≠ 0) (hW : W ≠ 0) :
    D (N/(d*G^p)) + C / ((d*G^p)*(W*G)) =
      (W * ((D N*d-N*D d)*G - (p:R)*N*d*D G) + d*C) /
        (d^2*W*G^(p+1)) := by
  rw [Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow]
  simp only [nsmul_eq_mul,smul_eq_mul]
  cases p with
  | zero =>
    simp only [pow_zero,pow_one,mul_one,Nat.cast_zero,mul_zero,zero_mul,zero_add,sub_zero]
    field_simp [hd,hG,hW]
  | succ k =>
    simp only [Nat.cast_succ,Nat.add_one_sub_one,pow_succ]
    field_simp [hd,hG,hW]
    ring

theorem ordinary_derivative (m : Connection) (cert : m.Checks) (f : Form) (v : Axis → R) (Dx Dt : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (ht : ∀ j, Dt (v j) = if j = Axis.t then 1 else 0)
    (s : R) (d : ℤ) (hs : (d:R)*s^2 = m.delta.eval v) (hd0 : (d:R)≠0) (hne : s≠0)
    (hw : (m.scale 1).eval v≠0) (hG : m.pole.eval v≠0) (hd : f.den.eval v≠0)
    (hc : ∀ i, Dx ((f.coeffs i).eval v)=0)
    (hxd : Dx (f.den.eval v)=0) (hxg : Dx (m.pole.eval v)=0) :
    Dt (m.value f v/s) = m.ordinary f v/s + Dx (m.exactPrimitive 1 f v s) := by
  have h := m.form_derivative cert 1 f v Dx Dt hx ht s d hs hd0 hne hw hG hc hxd hxg
  rw [h]
  congr 2
  rw [value, show (m.den 1).eval v = (m.scale 1).eval v*m.pole.eval v from rfl,
    quotient_rule Dt _ _ _ _ _ _ hd hG hw]
  simp only [ordinary,ordinaryDen,ordinaryNum,eval_pow,eval_sub,eval_add,Expr.eval,
    ← Expr.deriv_eval Dt v .t ht,Int.cast_natCast]

theorem transverse_derivative (m : Connection) (cert : m.Checks) (f : Form) (v : Axis → R) (Dx Dz : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (hz : ∀ j, Dz (v j) = if j = Axis.y then 1 else 0)
    (s : R) (d : ℤ) (hs : (d:R)*s^2 = m.delta.eval v) (hd0 : (d:R)≠0) (hne : s≠0)
    (hw : (m.scale 0).eval v≠0) (hG : m.pole.eval v≠0) (hd : f.den.eval v≠0)
    (hc : ∀ i, Dx ((f.coeffs i).eval v)=0)
    (hxd : Dx (f.den.eval v)=0) (hxg : Dx (m.pole.eval v)=0)
    (hzd : Dz (f.den.eval v)=0) :
    Dz (m.value f v/s) = m.transverse f v/s + Dx (m.exactPrimitive 0 f v s) := by
  have h := m.form_derivative cert 0 f v Dx Dz hx hz s d hs hd0 hne hw hG hc hxd hxg
  rw [h]
  congr 2
  rw [value, show (m.den 0).eval v = (m.scale 0).eval v*m.pole.eval v from rfl,
    quotient_rule Dz _ _ _ _ _ _ hd hG hw]
  simp only [transverse,transverseDen,transverseNum,eval_sub,eval_add,Expr.eval,
    ← Expr.deriv_eval Dz v .y hz,Int.cast_natCast,hzd,mul_zero,sub_zero]
  field_simp [hd,hw,hG]

end P10_A264947.Elliptic.Connection
