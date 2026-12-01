import P10_A264947.Type22ConnectionData

/-! Six original type-22 elliptic connection identities. The basis denominators
are 2(9G) and 4(9G); one archived primitive also requires a factor y. -/
namespace P10_A264947.Type22
open Grid
open scoped Type211.Hermite
open Type211.Hermite (eval_mul)

def primitiveDen (a : Fin 2) : Expr := denominator a * y
private def commonNum (a : Fin 2) (i : Fin 3) : Expr := numerator a i * y
private def residual (a : Fin 2) (i : Fin 3) : Expr :=
  let M := primitive a i
  .add (.add
    (.neg (.mul (.pow (.var .X) i.val) (.mul (delta.differentiate (direction a)) (primitiveDen a))))
    (.neg (.mul (.const 2) (.mul (commonNum a i) delta))))
    (.add (.neg (.mul (.const 2) (.mul (M.differentiate .X) delta)))
      (.mul M (delta.differentiate .X)))

private theorem checks : ∀ (a : Fin 2) (i : Fin 3),
    (residual a i).tidy.normZero = true ∧
    ((primitiveDen a).differentiate .X).tidy.normZero = true := by native_decide

theorem connection_cleared {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (a : Fin 2) (i : Fin 3) (v : Axis → R) (Dx Du : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j) = if j = direction a then 1 else 0) :
    let D := delta.eval v
    let den := (primitiveDen a).eval v
    let M := (primitive a i).eval v
    Dx den = 0 ∧
      -(v .X ^ i.val * (Du D * den)) - 2*((commonNum a i).eval v*D) -
        2*(Dx M * D) + M*Dx D = 0 := by
  obtain ⟨hp, hd⟩ := checks a i
  constructor
  · rw [Expr.deriv_eval Dx v .X hx]
    simpa only [Expr.eval_tidy] using Expr.normZero_sound _ hd v
  · have h := Expr.normZero_sound _ hp v
    rw [Expr.eval_tidy] at h
    simp only [residual, Expr.eval, ← Expr.deriv_eval Du v _ hu, ← Expr.deriv_eval Dx v _ hx] at h
    push_cast at h
    linear_combination h

/-- The derivative of each elliptic basis differential is the archived
connection plus the derivative of its displayed X-primitive. -/
private theorem elliptic_connection_aux {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (a : Fin 2) (i : Fin 3) (v : Axis → R) (Dx Du : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j) = if j = direction a then 1 else 0)
    (s : R) (hs : s^2 = delta.eval v) (hne : s ≠ 0)
    (hden : (primitiveDen a).eval v ≠ 0) :
    Du ((v .X)^i.val / s) =
      ((commonNum a i).eval v / (primitiveDen a).eval v) / s +
      Dx (((primitive a i).eval v / (primitiveDen a).eval v) / s) := by
  obtain ⟨hxd, he⟩ := connection_cleared a i v Dx Du hx hu
  have hsx := congrArg Dx hs
  have hsu := congrArg Du hs
  simp only [Derivation.leibniz_pow, smul_eq_mul, Nat.reduceSub, pow_one, two_nsmul] at hsx hsu
  have hux : Du (v .X) = 0 := by
    rw [hu]
    by_cases ha : a=0 <;> simp [direction, ha]
  have hup : Du ((v .X)^i.val) = 0 := by simp [hux]
  simp only [Derivation.leibniz_div, smul_eq_mul, hup, hxd, mul_zero, zero_sub, sub_zero]
  rw [← hsx, ← hsu, ← hs] at he
  have hscaled : -(v .X^i.val * Du s) * (primitiveDen a).eval v =
      (commonNum a i).eval v * s + s * Dx ((primitive a i).eval v) -
        (primitive a i).eval v * Dx s := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:R) ≠ 0) hne)
    linear_combination he
  field_simp [hne,hden]
  linear_combination hscaled


/-- Differentiating any of the three elliptic basis forms in y or t gives
the archived basis connection and an exact X derivative. -/
theorem elliptic_connection {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (a : Fin 2) (i : Fin 3) (v : Axis → R) (Dx Du : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j) = if j = direction a then 1 else 0)
    (s : R) (hs : s^2 = delta.eval v) (hne : s≠0)
    (hden : (denominator a).eval v ≠ 0) (hy : v .y ≠ 0) :
    Du ((v .X)^i.val/s) = ((numerator a i).eval v/(denominator a).eval v)/s +
      Dx (((primitive a i).eval v/(primitiveDen a).eval v)/s) := by
  have hp : (primitiveDen a).eval v≠0 := mul_ne_zero hden hy
  have h := elliptic_connection_aux a i v Dx Du hx hu s hs hne hp
  rw [h]
  congr 2
  change (numerator a i).eval v*v .y/((denominator a).eval v*v .y)=_
  rw [mul_div_mul_right _ _ hy]

end P10_A264947.Type22
