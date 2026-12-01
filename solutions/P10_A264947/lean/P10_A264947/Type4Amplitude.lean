import P10_A264947.Type4Connection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-! Type-4 reduction of the original quartic amplitude in the elliptic
coordinate X. The coefficients of the quartic come from the original Δ. -/
namespace P10_A264947.Type4
open Grid

@[local simp] private theorem deriv_numeral {R : Type*} [Field R] [Algebra ℚ R]
    (D : Derivation ℚ R R) (n : ℕ) [n.AtLeastTwo] : D (ofNat(n) : R) = 0 := by
  simpa only [Nat.cast_ofNat] using D.map_natCast (ofNat(n) : ℕ)

private def quarticExpr : Expr :=
  let X := Expr.var Axis.X
  (deltaCoeff 0).add (X.mul ((deltaCoeff 1).add (X.mul ((deltaCoeff 2).add
    (X.mul ((deltaCoeff 3).add (X.mul (deltaCoeff 4))))))))

private def derivativeExpr : Expr :=
  let X := Expr.var Axis.X
  (deltaCoeff 1).add (X.mul ((Expr.mul (.const 2) (deltaCoeff 2)).add (X.mul
    ((Expr.mul (.const 3) (deltaCoeff 3)).add (X.mul (.mul (.const 4) (deltaCoeff 4)))))))

private theorem quartic_samples :
    GridZero ((delta.add (.neg quarticExpr)).tidy) ∧
    GridZero (((delta.differentiate .X).add (.neg derivativeExpr)).tidy) ∧
    GridZero (((deltaCoeff 4).add (.mul (.const 27) (.pow (.var .t) 2))).tidy) ∧
    (∀ i : Fin 5, GridZero (((deltaCoeff i.val).differentiate .X).tidy)) := by native_decide

def chartCoeff {R : Type*} [CommRing R] (v : Axis → R) (j : ℕ) := (deltaCoeff j).eval v

private theorem quartic_data {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (v : Axis → R) (Dx : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0) :
    let x := v Axis.X
    let d := chartCoeff v
    delta.eval v = d 0 + x*(d 1 + x*(d 2 + x*(d 3 + x*d 4))) ∧
    Dx (delta.eval v) = d 1 + x*(2*d 2+x*(3*d 3+x*(4*d 4))) ∧
    d 4 = -27*(v Axis.t)^2 ∧ ∀ i : Fin 5, Dx (d i.val) = 0 := by
  obtain ⟨h0,h1,h4,hc⟩ := quartic_samples
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := eval_zero _ h0 v
    apply sub_eq_zero.mp
    simpa only [Expr.eval_tidy, quarticExpr, Expr.eval, chartCoeff, sub_eq_add_neg] using h
  · have h := eval_zero _ h1 v
    rw [Expr.deriv_eval Dx v _ hx]
    apply sub_eq_zero.mp
    simpa [Expr.eval_tidy, derivativeExpr, Expr.eval, chartCoeff, sub_eq_add_neg] using h
  · have h := eval_zero _ h4 v
    simp [Expr.eval] at h
    unfold chartCoeff
    linear_combination h
  · intro i
    simpa [chartCoeff, Expr.deriv_eval Dx v _ hx] using eval_zero _ (hc i) v

private def red3 {R : Type*} [Field R] (x : R) (d : ℕ → R) : R :=
  -(d 1 + 2*d 2*x + 3*d 3*x^2)/(4*d 4)

private def red4 {R : Type*} [Field R] (x : R) (d : ℕ → R) : R :=
  -(d 0 + 3/2*d 1*x + 2*d 2*x^2 + 5/2*d 3*red3 x d)/(3*d 4)

def reducedAmplitude {R : Type*} [Field R] (x c : R) (d : ℕ → R) : R :=
  c^4 + 4*c^3*x + 6*c^2*x^2 + 4*c*red3 x d + red4 x d

def xPrimitive {R : Type*} [Field R] (x c : R) (d : ℕ → R) : R :=
  x/(3*d 4) + (4*c)/(2*d 4) - 5*d 3/(12*d 4^2)

/-- Coefficient vector of the degree-two representative. Its i-th entry
is `Poly(hr,X).nth(i)` in the independent type-4 checker. -/
def reducedCoefficients {R : Type*} [Field R] (c : R) (d : ℕ → R) (i : Fin 3) : R :=
  let r₃ := -((![d 1, 2*d 2, 3*d 3] : Fin 3 → R) i)/(4*d 4)
  let r₄ := -((![d 0, 3/2*d 1, 2*d 2] : Fin 3 → R) i + 5/2*d 3*r₃)/(3*d 4)
  (![c^4,4*c^3,6*c^2] : Fin 3 → R) i + 4*c*r₃ + r₄

theorem reducedCoefficients_spec {R : Type*} [Field R] [CharZero R]
    (x c : R) (d : ℕ → R) (hd : d 4 ≠ 0) :
    reducedAmplitude x c d = ∑ i : Fin 3, reducedCoefficients c d i * x^i.val := by
  rw [Fin.sum_univ_three]
  simp [reducedCoefficients, reducedAmplitude, red4, red3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> field_simp [hd] <;> ring

/-- The common pole polynomial G of the y-Hermite representation. -/
def hermitePoleProduct {R : Type*} [CommRing R] (y t : R) : R :=
  (y+3*t+1)*(y^2+4*t*y+4*t^2-4*t)*(y^2+12*t*y+36*t^2-4*t)*
    (8*y^3+(36*t-1)*y^2+(54*t^2-30*t)*y+27*t^3+18*t^2+3*t)

def amplitudeDenominator {R : Type*} [CommRing R] (y t : R) := 2*(1+y+3*t)

/-- The three univariate-in-y coefficients called `Nraw` in
`verify_orbit4.py`. The Hermite form starts with `Nraw/G³`. -/
def rawNumerator {R : Type*} [Field R] (v : Axis → R) (i : Fin 3) : R :=
  reducedCoefficients (2-v .y-2*v .t) (chartCoeff v) i *
    (hermitePoleProduct (v .y) (v .t) / amplitudeDenominator (v .y) (v .t))^3

private theorem quartic_reduction {R : Type*} [Field R] [CharZero R]
    (x c : R) (d : ℕ → R) (hd : d 4 ≠ 0) :
    (x+c)^4 = reducedAmplitude x c d +
      1/(3*d 4)*(d 0+x*(d 1+x*(d 2+x*(d 3+x*d 4)))) +
      xPrimitive x c d*(d 1+x*(2*d 2+x*(3*d 3+x*(4*d 4))))/2 := by
  unfold reducedAmplitude xPrimitive red4 red3
  field_simp [hd] <;> ring

private theorem xPrimitive_deriv {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (Dx : Derivation ℚ R R) (x c : R) (d : ℕ → R) (hx : Dx x = 1)
    (hc : Dx c = 0) (h3 : Dx (d 3) = 0) (h4 : Dx (d 4) = 0) (hd : d 4 ≠ 0) :
    Dx (xPrimitive x c d) = 1/(3*d 4) := by
  simp [xPrimitive, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, hx, hc, h3, h4] <;> field_simp [hd] <;> ring

/-- The original numerator, with the archived exact X-primitive before the
common factor `(2(1+y+3t))⁻³` is applied. -/
theorem amplitude_exact {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (v : Axis → R) (Dx : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (s : R) (hs : s^2 = delta.eval v) (hne : s ≠ 0) (ht : v Axis.t ≠ 0) :
    let x := v Axis.X
    let c := 2-v Axis.y-2*v Axis.t
    let d := chartCoeff v
    (x+c)^4/s = reducedAmplitude x c d/s + Dx (xPrimitive x c d*s) := by
  let c := 2-v Axis.y-2*v Axis.t
  let d := chartCoeff v
  obtain ⟨hpoly, hdpoly, h4, hconst⟩ := quartic_data v Dx hx
  have hd : d 4 ≠ 0 := by dsimp [d]; rw [h4]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  have hc : Dx c = 0 := by simp [c, Derivation.leibniz, hx]
  have hp := xPrimitive_deriv Dx (v .X) c d (by simp [hx]) hc (hconst 3) (hconst 4) hd
  have hg := quartic_reduction (v .X) c d hd
  change (v Axis.X+c)^4/s = reducedAmplitude (v Axis.X) c d/s + Dx (xPrimitive (v Axis.X) c d*s)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
  apply (div_eq_iff hne).mpr
  rw [add_mul, div_mul_cancel₀ _ hne]
  have hds := congrArg Dx hs
  simp only [Derivation.leibniz_pow, smul_eq_mul, Nat.reduceSub, pow_one, two_nsmul] at hds
  dsimp only [d] at hg ⊢
  rw [← hpoly, ← hdpoly, ← hds, ← hs] at hg
  linear_combination hg

/-- The actual h₄ from the chart equals the archived initial Hermite
basis row plus an exact derivative in X. Only the three named
denominators s, G and `2(1+y+3t)` are used in this chart, with
`d₄ = -27t²` handled by the nonvanishing of t. -/
theorem raw_amplitude_exact {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]
    (v : Axis → R) (Dx : Derivation ℚ R R)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (s : R) (hs : s^2 = delta.eval v) (hne : s ≠ 0) (ht : v Axis.t ≠ 0)
    (hH : amplitudeDenominator (v .y) (v .t) ≠ 0)
    (hG : hermitePoleProduct (v .y) (v .t) ≠ 0) :
    let x := v Axis.X
    let y := v Axis.y
    let t := v Axis.t
    let H := amplitudeDenominator y t
    let G := hermitePoleProduct y t
    (x+2-y-2*t)^4/H^3/s =
      (∑ i : Fin 3, rawNumerator v i/G^3 * (x^i.val/s)) +
      Dx ((xPrimitive x (2-y-2*t) (chartCoeff v)*s)/H^3) := by
  let x := v Axis.X
  let c := 2-v .y-2*v .t
  let d := chartCoeff v
  let H := amplitudeDenominator (v .y) (v .t)
  let G := hermitePoleProduct (v .y) (v .t)
  let B := xPrimitive x c d * s
  have Hne : H ≠ 0 := hH
  have Gne : G ≠ 0 := hG
  have d4 : d 4 ≠ 0 := by
    obtain ⟨_, _, he, _⟩ := quartic_data v Dx hx
    change chartCoeff v 4 ≠ 0
    rw [he]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  have dH : Dx H = 0 := by simp [H, amplitudeDenominator, Derivation.leibniz, hx]
  have dB : Dx (B/H^3) = Dx B/H^3 := by
    rw [Derivation.leibniz_div]
    simp [Derivation.leibniz_pow, dH, smul_eq_mul] <;> field_simp [Hne] <;> ring
  have basis :
      (∑ i : Fin 3, rawNumerator v i/G^3*(x^i.val/s)) =
        (reducedAmplitude x c d/s)/H^3 := by
    rw [reducedCoefficients_spec _ _ _ d4, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change ((reducedCoefficients c d i*(G/H)^3)/G^3)*(x^i.val/s) =
      (reducedCoefficients c d i*x^i.val/s)/H^3
    field_simp [Hne,Gne,hne] <;> ring
  have reduced : (x+c)^4/s = reducedAmplitude x c d/s + Dx B :=
    amplitude_exact v Dx hx s hs hne ht
  change (x+2-v .y-2*v .t)^4/H^3/s =
    (∑ i : Fin 3, rawNumerator v i/G^3*(x^i.val/s)) + Dx (B/H^3)
  rw [basis, dB, show x+2-v .y-2*v .t = x+c by dsimp only [c]; ring]
  calc
    _ = ((x+c)^4/s)/H^3 := by ring
    _ = _ := by rw [reduced, add_div]

end P10_A264947.Type4
