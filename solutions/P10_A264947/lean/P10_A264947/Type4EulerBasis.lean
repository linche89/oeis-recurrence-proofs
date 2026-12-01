import P10_A264947.Type4Hermite
import P10_A264947.Type4Compression
import Mathlib.Combinatorics.Enumerative.Stirling

/-! The ordinary order-six telescoper in the Hermite archive and the
Euler-basis operator in the Ore certificate differ exactly by t². -/
namespace P10_A264947.Type4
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
    (.neg (.mul (.pow (.var .t) 2) (Hermite.operatorRow k)))

private theorem column_samples : ∀ k : Fin 7, GridZero (residualColumn k).tidy := by
  native_decide

/-- Compare the two independently archived coefficient tables. -/
theorem ordinary_column {F : Type*} [Field F] [CharZero F] (v : Axis → F) (k : Fin 7) :
    (v .t)^k.val * (∑ j : Fin 7, val (v .t) (baseTheta.getD j.val []) * (Nat.stirlingSecond j.val k.val : F)) =
    (v .t)^2 * (Hermite.operatorRow k).eval v := by
  have h := eval_zero _ (column_samples k) v
  apply sub_eq_zero.mp
  rw [Fin.sum_univ_eq_sum_range (fun j => val (v .t) (baseTheta.getD j []) * (Nat.stirlingSecond j k.val : F))]
  simpa only [Expr.eval_tidy, residualColumn, Expr.eval, eval_column, sub_eq_add_neg] using h

private def expansion {F : Type*} [CommRing F] (W : ℕ → F) (j : ℕ) : F :=
  ∑ k : Fin 7, (Nat.stirlingSecond j k.val : F) * W k.val

/-- Stirling expansion of the first seven Euler iterates on an arbitrary closed period. -/
theorem euler_iterations {K F : Type*} [Field K] [CommRing F] [Algebra K F]
    (P : ClosedPeriod K F) (D : Derivation K F F) (hθ : ∀ f, P.theta f = (P.t:F)*D f)
    (φ : F) (j : Fin 7) :
    P.theta^[j.val] φ = expansion (fun k => (P.t:F)^k * D^[k] φ) j.val := by
  let W (k : ℕ) := (P.t:F)^k * D^[k] φ
  have htpow (k : ℕ) : P.theta ((P.t:F)^k) = (k:F)*(P.t:F)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ, Derivation.leibniz, smul_eq_mul, P.theta_t, ih, Nat.cast_succ]
      ring
  have hw (k : ℕ) : P.theta (W k) = (k:F)*W k + W (k+1) := by
    simp only [W, Derivation.leibniz, smul_eq_mul, htpow, hθ (D^[k] φ),
      pow_succ, Function.iterate_succ_apply']
    ring
  have hs (i : Fin 6) : P.theta (expansion W i.val) = expansion W (i.val+1) := by
    simp only [expansion, map_sum, Derivation.leibniz, smul_eq_mul,
      Derivation.map_natCast, mul_zero, add_zero, hw]
    fin_cases i <;> norm_num [Fin.sum_univ_succ, Nat.stirlingSecond] <;> ring
  have allj (k : ℕ) (hk : k ≤ 6) : P.theta^[k] φ = expansion W k := by
    induction k with
    | zero => simp [expansion, Fin.sum_univ_succ, Nat.stirlingSecond, W]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact hs ⟨k,by omega⟩
  exact allj j.val (by omega)

/-- Apply the checked change of basis to a form. Here θ=t·D_t and
the chosen chart coordinate t equals the unit in the closed-period model. -/
theorem baseTheta_action {K F : Type*} [Field K] [Field F] [Algebra K F] [CharZero F]
    (P : ClosedPeriod K F) (D : Derivation K F F) (hθ : ∀ f, P.theta f = (P.t:F)*D f)
    (v : Axis → F) (ht : v .t = (P.t:F)) (φ : F) :
    action P baseTheta φ = (P.t:F)^2 *
      ∑ k : Fin 7, (Hermite.operatorRow k).eval v * D^[k.val] φ := by
  let B (j : Fin 7) := val (P.t:F) (baseTheta.getD j.val [])
  let t : F := (P.t:F)
  have len : baseTheta.length = 7 := by native_decide
  calc
    _ = ∑ j : Fin 7, B j * ∑ k : Fin 7, (Nat.stirlingSecond j.val k.val : F) * (t^k.val*D^[k.val] φ) := by
      rw [action, len, ← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro j _
      rw [euler_iterations P D hθ φ j]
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
        t^2 * (Hermite.operatorRow k).eval v at hc
      rw [hc]
      ring

/-- The prefactor t² is transverse-constant, so an exact relation for
the archived ordinary operator is an exact relation for the base Euler
operator consumed by the Ore compression. -/
theorem baseTheta_exact_of_ordinary {K F : Type*} [Field K] [Field F] [Algebra K F] [CharZero F]
    (P : ClosedPeriod K F) (D : Derivation K F F) (hθ : ∀ f, P.theta f = (P.t:F)*D f)
    (v : Axis → F) (ht : v .t = (P.t:F)) (φ : F)
    (h : Exact P (∑ k : Fin 7, (Hermite.operatorRow k).eval v * D^[k.val] φ)) :
    Exact P (action P baseTheta φ) := by
  rw [baseTheta_action P D hθ v ht φ]
  exact exact_scale P h _ (by simp [P.dx_t]) (by simp [P.dy_t])

end P10_A264947.Type4
