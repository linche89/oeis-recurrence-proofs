import P10_A264947.MellinOperators
import P10_A264947.EulerAction
import P10_A264947.GridRingCheck
import P10_A264947.GridNormalize

/-! Regroup the forward-shift version of a Mellin certificate into its
original ordinary or Euler differential coefficient polynomials. -/
namespace P10_A264947.Mellin
open Grid Finset EulerAction

def coefficientPoly (q : List ℤ) : Expr :=
  q.foldr (fun c p => .add (.const c) (.mul (.var .t) p)) (.const 0)

theorem coefficientPoly_eval {R : Type*} [CommRing R] (v : Axis → R) (q : List ℤ) :
    (coefficientPoly q).eval v = val (v .t) q := by
  induction q with
  | nil => simp [coefficientPoly,EulerAction.val,Expr.eval]
  | cons c q ih =>
    change (c:R)+v .t*(coefficientPoly q).eval v = (c:R)+v .t*EulerAction.val (v .t) q
    rw [ih]

private def shiftColumn (o : OrbitOperator) (k : ℕ) : ℕ → Expr
  | 0 => .const 0
  | j+1 => .add (shiftColumn o k j) (.mul (.const (o.entry j k))
      (.pow (.var .t) (o.exponent j k).toNat))

def OrbitOperator.regroupCheck (o : OrbitOperator) : Bool :=
  (List.range o.differential.length).all fun k =>
    (Expr.add (shiftColumn o k (o.order+1)) (.neg (coefficientPoly (o.differential.getD k [])))).tidy.normZero

theorem regroup22 : operator22.regroupCheck=true := by native_decide
theorem regroup31 : operator31.regroupCheck=true := by native_decide
theorem regroup211 : operator211.regroupCheck=true := by native_decide

private theorem entry_zpow {R : Type*} [CommRing R] (o : OrbitOperator) (j k : ℕ) (u : Rˣ) :
    (o.entry j k : R)*((u^(o.exponent j k) : Rˣ):R) =
      (o.entry j k : R)*(u:R)^(o.exponent j k).toNat := by
  by_cases h : 0 ≤ o.exponent j k
  · conv_lhs => rw [← Int.toNat_of_nonneg h, zpow_natCast]
    rw [Units.val_pow_eq_pow_val]
  · simp [OrbitOperator.entry,h]

private theorem shiftColumn_eval {R : Type*} [CommRing R] (o : OrbitOperator) (v : Axis → R)
    (k m : ℕ) : (shiftColumn o k m).eval v =
    ∑ j ∈ range m, (o.entry j k : R)*(v .t)^(o.exponent j k).toNat := by
  induction m with
  | zero => simp [shiftColumn,Expr.eval]
  | succ m ih => simp [shiftColumn,Expr.eval,sum_range_succ,ih]

theorem OrbitOperator.regroup_column {R : Type*} [CommRing R] (o : OrbitOperator)
    (hc : o.regroupCheck=true) (u : Rˣ) (k : Fin o.differential.length) :
    (∑ j : Fin (o.order+1), (o.entry j.val k.val:R)*((u^(o.exponent j.val k.val):Rˣ):R)) =
      val (u:R) (o.differential.getD k.val []) := by
  let v := coords (0:R) 0 (u:R)
  have h := List.all_eq_true.mp hc k.val (List.mem_range.mpr k.isLt)
  have he := Expr.normZero_sound _ h v
  rw [Expr.eval_tidy] at he
  change (shiftColumn o k.val (o.order+1)).eval v + -(coefficientPoly _).eval v = 0 at he
  rw [shiftColumn_eval,coefficientPoly_eval] at he
  simp only [entry_zpow]
  rw [Fin.sum_univ_eq_sum_range (fun j => (o.entry j k.val:R)*(u:R)^(o.exponent j k.val).toNat)]
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg,v,coords] using he)

theorem OrbitOperator.exactOn_of_differential {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (o : OrbitOperator) (hc : o.regroupCheck=true) (P : ClosedPeriod K R) (φ : R)
    (h : Exact P (∑ k : Fin o.differential.length, val (P.t:R) (o.differential.getD k.val []) *
      (if o.kind = .ordinary then (dt P)^[k.val] φ else P.theta^[k.val] φ))) :
    o.exactOn P φ := by
  obtain ⟨f,g,he⟩ := h
  refine ⟨f,g,?_⟩
  rw [← he,sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← o.regroup_column hc P.t k,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc]

end P10_A264947.Mellin
