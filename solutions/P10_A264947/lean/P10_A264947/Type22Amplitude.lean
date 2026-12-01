import P10_A264947.Type22ConnectionData

/-! The actual type-22 amplitude modulo its explicit transverse X derivative. -/
namespace P10_A264947.Type22
open Grid
open Type211 (quartic reduced)
open scoped Type211.Hermite
open Type211.Hermite (eval_add eval_mul eval_sub eval_pow eval_nat)

private theorem independent : ∀ j : Fin 11, ((coeff j.val).differentiate .X).tidy.normZero = true := by
  native_decide

theorem quartic_coefficients_constant {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (v : Axis → R) (Dx : Derivation ℚ R R) (hx : ∀ j, Dx (v j)=if j=Axis.X then 1 else 0)
    (i : Fin 11) : Dx ((coeff i.val).eval v)=0 := by
  rw [Expr.deriv_eval Dx v .X hx]
  simpa only [Expr.eval_tidy] using Expr.normZero_sound _ (independent i) v

/-- The rational N²/((y−4)²H) numerator divided by the signed square root is
the reduced quadratic row plus the derivative of a specified X primitive.
The signed square root in this statement is four times its original value. -/
theorem amplitude_exact {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (v : Axis → R) (s : R) (Dx : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j)=if j=Axis.X then 1 else 0)
    (hs : s^2=delta.eval v) (hne : s≠0) (h4 : (coeff 4).eval v≠0) :
    (ampNum.eval v/ampDen.eval v)/s =
      reduced (v .X) (fun j => (coeff j).eval v) (fun j => (coeff (5+j)).eval v/ampDen.eval v)/s +
      Dx (Type211.primitive (v .X) (fun j => (coeff j).eval v)
        (fun j => (coeff (5+j)).eval v/ampDen.eval v)*s) := by
  let d (i : ℕ) := (coeff (min i 4)).eval v
  let h (i : ℕ) := (coeff (5+min i 4)).eval v/ampDen.eval v
  have hc (i : ℕ) (hi : i<11) := quartic_coefficients_constant v Dx hx ⟨i,hi⟩
  have dc (i : ℕ) : Dx (d i)=0 := hc _ (by omega)
  have numer (i : ℕ) : Dx ((coeff (5+min i 4)).eval v)=0 := hc _ (by omega)
  have hden : Dx (ampDen.eval v)=0 := hc 10 (by decide)
  have hcons (i : ℕ) : Dx (h i)=0 := by simp [h,Derivation.leibniz_div,numer,hden,smul_eq_mul]
  have source : quartic (v .X) h=ampNum.eval v/ampDen.eval v := by
    let A (k : ℕ) := (coeff k).eval v
    let Q := ampDen.eval v
    let X := v .X
    change A 5/Q+X*(A 6/Q+X*(A 7/Q+X*(A 8/Q+X*(A 9/Q)))) =
      (A 5+X*(A 6+X*(A 7+X*(A 8+X*A 9))))/Q
    ring
  rw [← source]
  exact Type211.quartic_exact (v .X) s d h Dx (hx .X |>.trans (if_pos rfl)) dc hcons h4 hs hne

/-- Identification of the archived amplitude and scaled square root with
the rational density from the original spectral pair. -/
theorem physical_amplitude (v : Axis → ℂ) (s : ℂ) :
    (ampNum.eval v/ampDen.eval v)/(4*s) =
      Type22Chart.formNumerator (v .X) (v .y) (v .t)/s/4 := by
  rw [(chart_values v).2.1,(chart_values v).2.2.1]
  unfold Type22Chart.formNumerator
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end P10_A264947.Type22
