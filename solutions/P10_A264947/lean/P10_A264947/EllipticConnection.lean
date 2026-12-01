import P10_A264947.GridNormalize
import P10_A264947.GridRingCheck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A cleared connection certificate for a square-root denominator. The
integer d allows a polynomial discriminant after clearing rational constants. -/
namespace P10_A264947.Elliptic
open Grid

structure Connection where
  delta : Expr
  pole : Expr
  scale : Fin 2 → Expr
  numerator : Fin 2 → Fin 3 → Expr
  primitive : Fin 2 → Fin 3 → Expr

def direction (a : Fin 2) := if a=0 then Axis.y else Axis.t
def Connection.den (c : Connection) (a : Fin 2) : Expr := .mul (c.scale a) c.pole

def Connection.residual (c : Connection) (a : Fin 2) (i : Fin 3) : Expr :=
  let m := c.primitive a i
  .add (.add
    (.neg (.mul (.pow (.var .X) i.val) (.mul (c.delta.differentiate (direction a)) (c.den a))))
    (.neg (.mul (.const 2) (.mul (c.numerator a i) c.delta))))
    (.add (.neg (.mul (.const 2) (.mul (m.differentiate .X) c.delta)))
      (.mul m (c.delta.differentiate .X)))

def Connection.Checks (c : Connection) := ∀ a i,
  (c.residual a i).tidy.normZero=true ∧ ((c.den a).differentiate .X).tidy.normZero=true

instance (c : Connection) : Decidable c.Checks := by unfold Connection.Checks; infer_instance

theorem Connection.exact {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (c : Connection) (cert : c.Checks) (a : Fin 2) (i : Fin 3)
    (v : Axis → R) (Dx Du : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j)=if j=Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j)=if j=direction a then 1 else 0)
    (s : R) (d : ℤ) (hs : (d:R)*s^2=c.delta.eval v) (hd : (d:R)≠0)
    (hne : s≠0) (hden : (c.den a).eval v≠0) :
    Du (v .X^i.val/s) = (c.numerator a i).eval v/(c.den a).eval v/s +
      Dx ((c.primitive a i).eval v/(c.den a).eval v/s) := by
  obtain ⟨hp,hn⟩ := cert a i
  have hxd : Dx ((c.den a).eval v)=0 := by
    rw [Expr.deriv_eval Dx v .X hx]
    simpa only [Expr.eval_tidy] using Expr.normZero_sound _ hn v
  have he := Expr.normZero_sound _ hp v
  rw [Expr.eval_tidy] at he
  simp only [Connection.residual,Expr.eval,← Expr.deriv_eval Du v _ hu,
    ← Expr.deriv_eval Dx v _ hx] at he
  push_cast at he
  have hsx := congrArg Dx hs
  have hsu := congrArg Du hs
  simp only [Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_intCast,smul_eq_mul,
    mul_zero,add_zero,Nat.reduceSub,pow_one,two_nsmul] at hsx hsu
  rw [← hsx,← hsu,← hs] at he
  have hux : Du (v .X)=0 := by
    rw [hu]; by_cases ha : a=0 <;> simp [direction,ha]
  have hup : Du (v .X^i.val)=0 := by simp [hux]
  have hscaled : -(v .X^i.val*Du s)*(c.den a).eval v =
      (c.numerator a i).eval v*s + s*Dx ((c.primitive a i).eval v) -
      (c.primitive a i).eval v*Dx s := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:R)≠0) hd) hne)
    linear_combination he
  simp only [Derivation.leibniz_div,smul_eq_mul,hup,hxd,mul_zero,zero_sub,sub_zero]
  field_simp [hne,hden]
  linear_combination hscaled

end P10_A264947.Elliptic
