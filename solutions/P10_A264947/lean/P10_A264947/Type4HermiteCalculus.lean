import P10_A264947.Type4Connection
import P10_A264947.EulerAction
import Mathlib.Algebra.BigOperators.Field

/-! Differentiate the three-dimensional elliptic basis modulo exact X
derivatives, then propagate its exact Hermite representatives through an
ordinary differential operator. -/
namespace P10_A264947.Type4
open Grid Finset Mellin EulerAction

/-- A zero degree bound in X certifies that the coefficient is constant
under the X-derivation. This applies directly to the packed Hermite rows. -/
theorem x_constant {F : Type*} [Field F] [Algebra ℚ F] [CharZero F]
    (v : Axis → F) (Dx : Derivation ℚ F F) (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (e : Expr) (h : e.bound .X = 0) : Dx (e.eval v) = 0 := by
  induction e with
  | const c => simp [Expr.eval]
  | var b =>
    have hb : b ≠ .X := by intro he; simp [Expr.bound, he] at h
    simp [Expr.eval, hx, hb]
  | add p q hp hq =>
    change max (p.bound .X) (q.bound .X) = 0 at h
    simp [Expr.eval, hp (by omega), hq (by omega)]
  | neg p hp => simp [Expr.eval, hp h]
  | mul p q hp hq =>
    change p.bound .X + q.bound .X = 0 at h
    simp [Expr.eval, Derivation.leibniz, hp (by omega), hq (by omega)]
  | pow p n hp =>
    cases n with
    | zero => simp [Expr.eval]
    | succ n =>
      change p.bound .X * (n+1) = 0 at h
      have hc : p.bound .X = 0 := (Nat.mul_eq_zero.mp h).resolve_right (by omega)
      simp [Expr.eval, hp hc]

theorem rational_Xconstant {F : Type*} [Field F] [Algebra ℚ F] [CharZero F]
    (v : Axis → F) (Dx : Derivation ℚ F F) (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (num den pole : Expr) (k : ℕ) (hn : num.bound .X=0) (hd : den.bound .X=0)
    (hp : pole.bound .X=0) :
    Dx (num.eval v / (den.eval v * (pole.eval v)^k)) = 0 := by
  simp [Derivation.leibniz_div, Derivation.leibniz, x_constant v Dx hx num hn,
    x_constant v Dx hx den hd, x_constant v Dx hx pole hp]

/-- The connection acts on a coefficient row by the product rule. Its
exact correction is the X-derivative of the weighted primitive row. -/
theorem hermite_row_derivative {F : Type*} [Field F] [Algebra ℚ F] [CharZero F]
    (a : Fin 2) (v : Axis → F) (Dx Du : Derivation ℚ F F)
    (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j) = if j = direction a then 1 else 0)
    (s : F) (hs : s^2=delta.eval v) (hne : s ≠ 0)
    (hden : ∀ i, (connection a i).denominator.eval v ≠ 0)
    (A : Fin 3 → F) (hA : ∀ i, Dx (A i)=0) :
    Du ((∑ i : Fin 3, A i*(v .X)^i.val)/s) =
      (∑ i : Fin 3, (Du (A i)*(v .X)^i.val +
        A i*((connection a i).numerator.eval v/(connection a i).denominator.eval v)))/s +
      Dx (∑ i : Fin 3, A i * (((connection a i).primitive.eval v/
        (connection a i).denominator.eval v)/s)) := by
  let x := v Axis.X
  let R (i : Fin 3) := (connection a i).numerator.eval v / (connection a i).denominator.eval v
  let B (i : Fin 3) := (connection a i).primitive.eval v / (connection a i).denominator.eval v / s
  have hrow (i : Fin 3) : Du (x^i.val/s) = R i/s + Dx (B i) :=
    elliptic_connection a i v Dx Du hx hu s hs hne (hden i)
  change Du ((∑ i, A i*x^i.val)/s) =
    (∑ i, (Du (A i)*x^i.val + A i*R i))/s + Dx (∑ i, A i*B i)
  calc
    _ = ∑ i, Du (A i*(x^i.val/s)) := by
      simp only [Finset.sum_div, mul_div_assoc, map_sum]
    _ = ∑ i, ((Du (A i)*x^i.val + A i*R i)/s + Dx (A i*B i)) := by
      apply sum_congr rfl
      intro i _
      simp only [Derivation.leibniz, smul_eq_mul, hrow, hA, mul_zero, add_zero]
      ring
    _ = _ := by rw [sum_add_distrib, ← Finset.sum_div, map_sum]

section Ordinary
variable {K F : Type*} [Field K] [CommRing F] [Algebra K F]

private theorem exact_plus (P : ClosedPeriod K F) {f g : F} (hf : Exact P f) (hg : Exact P g) :
    Exact P (f+g) := by
  obtain ⟨x,y,hf⟩ := hf
  obtain ⟨x',y',hg⟩ := hg
  exact ⟨x+x',y+y',by rw [hf,hg,map_add,map_add]; ring⟩

private theorem exact_differentiate (P : ClosedPeriod K F) (D : Derivation K F F)
    (hx : ∀ b, D (P.dx b) = P.dx (D b)) (hy : ∀ b, D (P.dy b) = P.dy (D b))
    {f : F} (hf : Exact P f) : Exact P (D f) := by
  obtain ⟨x,y,h⟩ := hf
  exact ⟨D x,D y,by rw [h,map_add,hx,hy]⟩

/-- If one ordinary derivative step in the Hermite table is valid
modulo the two transverse derivatives, all of the first N steps are valid. -/
theorem hermite_iter (P : ClosedPeriod K F) (D : Derivation K F F)
    (hx : ∀ b, D (P.dx b) = P.dx (D b)) (hy : ∀ b, D (P.dy b) = P.dy (D b))
    (φ : F) (form : ℕ → F) (N : ℕ) (hinit : Exact P (φ - form 0))
    (hstep : ∀ k < N, Exact P (D (form k) - form (k+1))) :
    ∀ k ≤ N, Exact P (D^[k] φ - form k) := by
  intro k
  induction k with
  | zero => exact fun _ => hinit
  | succ k ih =>
    intro hk
    have h := exact_plus P (exact_differentiate P D hx hy (ih (by omega))) (hstep k (by omega))
    rw [Function.iterate_succ_apply']
    simpa only [map_sub, sub_add_sub_cancel] using h

/-- The last relation of the archive closes the ordinary scalar
operator once the Hermite representatives, including the initial form,
are known. The polynomial coefficients may vary with t. -/
theorem hermite_operator_exact (P : ClosedPeriod K F) (D : Derivation K F F)
    (hx : ∀ b, D (P.dx b) = P.dx (D b)) (hy : ∀ b, D (P.dy b) = P.dy (D b))
    (φ : F) (form coeff : ℕ → F) (N : ℕ) (hinit : Exact P (φ-form 0))
    (hstep : ∀ k < N, Exact P (D (form k)-form (k+1)))
    (hcx : ∀ k ≤ N, P.dx (coeff k) = 0) (hcy : ∀ k ≤ N, P.dy (coeff k) = 0)
    (hterminal : Exact P (∑ k ∈ range (N+1), coeff k*form k)) :
    Exact P (∑ k ∈ range (N+1), coeff k*D^[k] φ) := by
  have hdiff := exact_sum P (N+1) (fun k => coeff k*(D^[k] φ-form k)) (by
    intro k hk
    exact exact_scale P (hermite_iter P D hx hy φ form N hinit hstep k (by omega))
      _ (hcx k (by omega)) (hcy k (by omega)))
  have h := exact_plus P hdiff hterminal
  simpa only [mul_sub, sum_sub_distrib, sub_add_cancel] using h

end Ordinary
end P10_A264947.Type4
