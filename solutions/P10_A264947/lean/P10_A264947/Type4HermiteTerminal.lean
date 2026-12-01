import P10_A264947.Type4Hermite
import P10_A264947.Type4HermiteCalculus

/-! The six terminal y-primitives in the type-4 Hermite certificate.
The row left over after the order-six relation is transverse-exact. -/
namespace P10_A264947.Type4.Hermite
open Grid Mellin EulerAction Finset

private def powerExpr (k : Fin 6) : Expr := .pow (.var .y) (basisPower k)

def terminalPrimitiveY {F : Type*} [Field F] (v : Axis → F) (s : F) (k : Fin 6) : F :=
  (powerExpr k).eval v * ((v .X)^(basisIndex k).val / s)

def terminalPrimitiveX {F : Type*} [Field F] (v : Axis → F) (s : F) (k : Fin 6) : F :=
  let c := connection 0 (basisIndex k)
  (powerExpr k).eval v * (c.primitive.eval v / c.denominator.eval v / s)

theorem terminal_basis_derivative {F : Type*} [Field F] [Algebra ℚ F] [CharZero F]
    (v : Axis → F) (Dx Dy : Derivation ℚ F F)
    (hx : ∀ i, Dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, Dy (v i) = if i = Axis.y then 1 else 0)
    (s : F) (hs : s^2 = delta.eval v) (hne : s ≠ 0) (hG : poleProduct.eval v ≠ 0)
    (k : Fin 6) :
    (finalBasis k).eval v / poleProduct.eval v / s =
      Dy (terminalPrimitiveY v s k) - Dx (terminalPrimitiveX v s k) := by
  let p := powerExpr k
  let i := basisIndex k
  let b := p.eval v
  let G := poleProduct.eval v
  let c := connection 0 i
  let x := v .X
  have hden : c.denominator.eval v = G := by
    have hh := connection_scale v 0 i
    simpa [c, G, rowScale, commonScale, Expr.eval] using hh
  have hw : Dx b = 0 := by simp [b,p,powerExpr,Expr.eval,hx]
  have hp : Dy b = (p.differentiate .y).eval v := Expr.deriv_eval Dy v .y hy p
  have hef := elliptic_connection 0 i v Dx Dy hx (by simpa [direction] using hy) s hs hne
    (show c.denominator.eval v ≠ 0 by rw [hden]; exact hG)
  change Dy (x^i.val/s) = (c.numerator.eval v/c.denominator.eval v)/s +
    Dx (c.primitive.eval v/c.denominator.eval v/s) at hef
  have hrow : (finalBasis k).eval v =
      Dy b*x^i.val*G + b*c.numerator.eval v := by
    change (p.differentiate .y).eval v*x^i.val*G + b*(connectionNum 0 i).eval v = _
    have hscale : (rowScale 0 i).eval v = 1 := by simp [rowScale, Expr.eval]
    have hnum : (connectionNum 0 i).eval v = c.numerator.eval v := by
      change (rowScale 0 i).eval v*c.numerator.eval v = _
      rw [hscale,one_mul]
    rw [hp,hnum]
  change (finalBasis k).eval v / G / s = Dy (b*(x^i.val/s)) -
    Dx (b*(c.primitive.eval v/c.denominator.eval v/s))
  rw [hrow, Derivation.leibniz, Derivation.leibniz, hef, hw]
  simp only [smul_eq_mul, mul_zero, add_zero]
  rw [hden]
  have hg : G ≠ 0 := hG
  field_simp [hg,hne] <;> ring

private theorem scalar_checks :
    (finalDen.differentiate .X).tidy.normZero = true ∧
    (finalDen.differentiate .y).tidy.normZero = true ∧
    ∀ k : Fin 6, ((finalWeight (7+k.val)).differentiate .X).tidy.normZero = true ∧
      ((finalWeight (7+k.val)).differentiate .y).tidy.normZero = true := by native_decide

private theorem scalar_constant {F : Type*} [Field F] [Algebra ℚ F] [CharZero F]
    (v : Axis → F) (D : Derivation ℚ F F) (a : Axis)
    (hd : ∀ i, D (v i) = if i = a then 1 else 0) (e : Expr)
    (he : (e.differentiate a).tidy.normZero = true) : D (e.eval v) = 0 := by
  rw [Expr.deriv_eval D v a hd]
  simpa only [Expr.eval_tidy] using Expr.normZero_sound _ he v

private theorem operator_constant_checks : ∀ k : Fin 7,
    ((operatorRow k).differentiate .X).tidy.normZero = true ∧
    ((operatorRow k).differentiate .y).tidy.normZero = true := by native_decide

/-- Each archived ordinary coefficient is a polynomial in t alone. -/
theorem operatorRow_constant {F : Type*} [Field F] [Algebra ℚ F] [CharZero F]
    (v : Axis → F) (D : Derivation ℚ F F) (a : Axis) (ha : a = .X ∨ a = .y)
    (hv : ∀ i, D (v i) = if i = a then 1 else 0) (k : Fin 7) :
    D ((operatorRow k).eval v) = 0 := by
  rcases ha with rfl|rfl
  · exact scalar_constant v D .X hv _ (operator_constant_checks k).1
  · exact scalar_constant v D .y hv _ (operator_constant_checks k).2

/-- The original seven ordinary differential coefficients, evaluated
on their seven reduced forms, yield an exact transverse derivative.
The proof constructs both primitives with the archived six weights. -/
theorem terminal_explicit {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F]
    [Algebra ℚ K] [Algebra K F] [Algebra ℚ F] [IsScalarTower ℚ K F]
    (P : ClosedPeriod K F) (v : Axis → F)
    (hx : ∀ i, P.dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, P.dy (v i) = if i = Axis.y then 1 else 0)
    (s : F) (hs : s^2 = delta.eval v) (hne : s ≠ 0)
    (hD : finalDen.eval v ≠ 0) (hG : poleProduct.eval v ≠ 0)
    (hf : ∀ k : Fin 7, (reduced k.val).den.eval v ≠ 0) :
    (∑ k : Fin 7, (operatorRow k).eval v * ((reduced k.val).fraction.value v/s)) =
      P.dx (∑ k : Fin 6, ((finalWeight (7+k.val)).eval v / finalDen.eval v)*terminalPrimitiveX v s k) +
      P.dy (-(∑ k : Fin 6, ((finalWeight (7+k.val)).eval v / finalDen.eval v)*terminalPrimitiveY v s k)) := by
  let W (k : Fin 6) := (finalWeight (7+k.val)).eval v / finalDen.eval v
  let X := terminalPrimitiveX v s
  let Y := terminalPrimitiveY v s
  obtain ⟨hdx,hdy,hw⟩ := scalar_checks
  have wt (D : Derivation ℚ F F) (a : Axis) (hv : ∀ i, D (v i) = if i = a then 1 else 0)
      (hd : (finalDen.differentiate a).tidy.normZero = true) (k : Fin 6)
      (hk : ((finalWeight (7+k.val)).differentiate a).tidy.normZero = true) : D (W k) = 0 := by
    exact (by simp [W, Derivation.leibniz_div, scalar_constant v D a hv _ hd,
      scalar_constant v D a hv _ hk])
  have convertTerm (k : Fin 6) :
      W k*((finalBasis k).eval v / poleProduct.eval v / s) =
      P.dy (W k*Y k) - P.dx (W k*X k) := by
    have wy : P.dy (W k) = 0 := wt (P.dy.restrictScalars ℚ) .y hy hdy k (hw k).2
    have wx : P.dx (W k) = 0 := wt (P.dx.restrictScalars ℚ) .X hx hdx k (hw k).1
    have ht := terminal_basis_derivative v (P.dx.restrictScalars ℚ) (P.dy.restrictScalars ℚ)
      hx hy s hs hne hG k
    change (finalBasis k).eval v / poleProduct.eval v / s = P.dy (Y k) - P.dx (X k) at ht
    simp only [ht, Derivation.leibniz, smul_eq_mul, wy, wx, mul_zero, add_zero, mul_sub]
  have h := congrArg (fun z : F => z/s) (terminal_identity v hD hG hf)
  change ((∑ k : Fin 7, (operatorRow k).eval v * (reduced k.val).fraction.value v) +
    (∑ k : Fin 6, W k*((finalBasis k).eval v/poleProduct.eval v)))/s = 0/s at h
  simp only [zero_div, add_div, Finset.sum_div, mul_div_assoc, convertTerm, sum_sub_distrib] at h
  change _ = P.dx (∑ k : Fin 6, W k*X k) + P.dy (-(∑ k : Fin 6, W k*Y k))
  rw [map_sum, map_neg, map_sum]
  linear_combination h

theorem terminal_exact {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F]
    [Algebra ℚ K] [Algebra K F] [Algebra ℚ F] [IsScalarTower ℚ K F]
    (P : ClosedPeriod K F) (v : Axis → F)
    (hx : ∀ i, P.dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, P.dy (v i) = if i = Axis.y then 1 else 0)
    (s : F) (hs : s^2 = delta.eval v) (hne : s ≠ 0)
    (hD : finalDen.eval v ≠ 0) (hG : poleProduct.eval v ≠ 0)
    (hf : ∀ k : Fin 7, (reduced k.val).den.eval v ≠ 0) :
    Exact P (∑ k : Fin 7, (operatorRow k).eval v * ((reduced k.val).fraction.value v/s)) :=
  ⟨_, _, terminal_explicit P v hx hy s hs hne hD hG hf⟩

end P10_A264947.Type4.Hermite
