import P10_A264947.Type4EulerBasis
import P10_A264947.Type22HermiteTerminal
import P10_A264947.Type22OreHeader
import P10_A264947.Type22PolynomialBounds

/-! Comparison of the order-six Euler base of the compression archive with
the actual order-six ordinary telescoper and its regular scalar denominator. -/
namespace P10_A264947.Type22.Ore
open Grid Mellin EulerAction Finset

private def tPolynomial : List ℤ → Expr
  | [] => .const 0
  | c::cs => .add (.const c) (.mul (.var .t) (tPolynomial cs))

private theorem eval_tPolynomial {F : Type*} [CommRing F] (v : Axis → F) (q : List ℤ) :
    (tPolynomial q).eval v = val (v .t) q := by
  induction q with
  | nil => simp [tPolynomial, Expr.eval]
  | cons c cs ih => simp [tPolynomial, Expr.eval, val_cons, ih]

private def column (k : ℕ) : ℕ → Expr
  | 0 => .const 0
  | j+1 => .add (column k j)
      (.mul (tPolynomial (baseTheta.getD j [])) (.const (Nat.stirlingSecond j k : ℤ)))

private theorem eval_column {F : Type*} [CommRing F] (v : Axis → F) (k m : ℕ) :
    (column k m).eval v = ∑ j ∈ range m, val (v .t) (baseTheta.getD j []) * (Nat.stirlingSecond j k : F) := by
  induction m with
  | zero => simp [column, Expr.eval]
  | succ j ih => simp [column, Expr.eval, eval_tPolynomial, sum_range_succ, ih]

private def residualColumn (k : Fin 7) : Expr :=
  .add (.mul (.pow (.var .t) k.val) (column k.val 7))
    (.neg (.mul (.pow (.var .t) 2) (Hermite.operatorCoeff k.val)))

private theorem column_samples : ∀ k : Fin 7, (residualColumn k).tidy.normZero=true := by
  native_decide

/-- Compare the two independently archived coefficient tables. -/
theorem ordinary_column {F : Type*} [Field F] [CharZero F] (v : Axis → F) (k : Fin 7) :
    (v .t)^k.val * (∑ j : Fin 7, val (v .t) (baseTheta.getD j.val []) * (Nat.stirlingSecond j.val k.val : F)) =
    (v .t)^2 * (Hermite.operatorCoeff k.val).eval v := by
  have h := Expr.normZero_sound _ (column_samples k) v
  apply sub_eq_zero.mp
  rw [Fin.sum_univ_eq_sum_range (fun j => val (v .t) (baseTheta.getD j []) * (Nat.stirlingSecond j k.val : F))]
  simpa only [Expr.eval_tidy, residualColumn, Expr.eval, eval_column, sub_eq_add_neg] using h

/-- Apply the checked change of basis to a form. Here θ=t·D_t and
the chosen chart coordinate t equals the unit in the closed-period model. -/
theorem baseTheta_action {K F : Type*} [Field K] [Field F] [Algebra K F] [CharZero F]
    (P : ClosedPeriod K F) (D : Derivation K F F) (hθ : ∀ f, P.theta f = (P.t:F)*D f)
    (v : Axis → F) (ht : v .t = (P.t:F)) (φ : F) :
    action P baseTheta φ = (P.t:F)^2 *
      ∑ k : Fin 7, (Hermite.operatorCoeff k.val).eval v * D^[k.val] φ := by
  let B (j : Fin 7) := val (P.t:F) (baseTheta.getD j.val [])
  let t : F := (P.t:F)
  have len : baseTheta.length = 7 := by native_decide
  calc
    _ = ∑ j : Fin 7, B j * ∑ k : Fin 7, (Nat.stirlingSecond j.val k.val : F) * (t^k.val*D^[k.val] φ) := by
      rw [action, len, ← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro j _
      rw [Type4.euler_iterations P D hθ φ j]
      rfl
    _ = ∑ k : Fin 7, (t^k.val * ∑ j : Fin 7, B j * (Nat.stirlingSecond j.val k.val : F)) * D^[k.val] φ := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      have hc := ordinary_column v k
      rw [ht] at hc
      change t^k.val * (∑ j : Fin 7, B j * (Nat.stirlingSecond j.val k.val : F)) =
        t^2 * (Hermite.operatorCoeff k.val).eval v at hc
      rw [hc]
      ring

/-- The prefactor t² is transverse-constant, so an exact relation for
the archived ordinary operator is an exact relation for the base Euler
operator in the type-22 Ore archive. -/
theorem baseTheta_exact_of_ordinary {K F : Type*} [Field K] [Field F] [Algebra K F] [CharZero F]
    (P : ClosedPeriod K F) (D : Derivation K F F) (hθ : ∀ f, P.theta f = (P.t:F)*D f)
    (v : Axis → F) (ht : v .t = (P.t:F)) (φ : F)
    (h : Exact P (∑ k : Fin 7, (Hermite.operatorCoeff k.val).eval v * D^[k.val] φ)) :
    Exact P (action P baseTheta φ) := by
  rw [baseTheta_action P D hθ v ht φ]
  exact exact_scale P h _ (by simp [P.dx_t]) (by simp [P.dy_t])


set_option maxRecDepth 8192 in
private theorem regular_denominator : Type22Poles.safeBoth denominator = true := by decide

/-- The scalar S in the large Ore multiplier is regular throughout the
same two disks as the 311 parameter fractions. -/
theorem denominator_ne (t : ℂ) (ht : t ≠ 0) (hg : ‖t‖ ≤ 1/1000 ∨ 1000 ≤ ‖t‖) : val t denominator ≠ 0 := by
  have eq (cs : List ℤ) : val t cs=Type22Poles.horner cs t := by
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [val_cons,Type22Poles.horner,ih]
  rw [eq]
  exact Type22Poles.nonzero _ _ ht hg regular_denominator

end P10_A264947.Type22.Ore
