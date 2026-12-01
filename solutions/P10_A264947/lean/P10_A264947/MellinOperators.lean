import P10_A264947.MellinPositive
import Lean.Data.Json

namespace P10_A264947.Mellin
open Finset Checks Actual41

inductive DerivativeKind
  | euler | ordinary
  deriving DecidableEq

/-- An operator from the research certificate, with the translation that places its
lowest forward shift at zero. Coefficient rows are indexed by derivative order. -/
structure OrbitOperator where
  kind : DerivativeKind
  offset : ℕ
  order : ℕ
  differential : List (List ℤ)

private def jsonRows (text : String) : List (List ℤ) :=
  ((Lean.Json.parse text).bind fun obj => obj.getObjValAs? (List (List ℤ)) "coefficients").toOption.getD []

def operator22 : OrbitOperator :=
  ⟨.euler,12,12,jsonRows (include_str "../../certificates/research/continuation_10_14/spectral22/orbit22_small_54_12.json")⟩
def operator31 : OrbitOperator :=
  ⟨.ordinary,247,253,jsonRows (include_str "../../certificates/research/continuation_10_14/spectral31/orbit31_operator.json")⟩
def operator211 : OrbitOperator :=
  ⟨.ordinary,142,145,jsonRows (include_str "../../certificates/research/continuation_10_14/combinatorics10/orbit211_operator.json")⟩

def OrbitOperator.exponent (o : OrbitOperator) (j k : ℕ) : ℤ :=
  (o.offset:ℤ) + (if o.kind = .ordinary then (k:ℤ) else 0) - j

def OrbitOperator.entry (o : OrbitOperator) (j k : ℕ) : ℤ :=
  let e := o.exponent j k
  if 0 ≤ e then (o.differential.getD k []).getD e.toNat 0 else 0

private def falling (j : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | k+1 => pmul [(j:ℤ)-k,1] (falling j k)

private def basis (kind : DerivativeKind) (j k : ℕ) : List ℤ :=
  match kind with
  | .euler => ppow [(j:ℤ),1] k
  | .ordinary => falling j k

/-- The table check compares every polynomial coefficient. Its support condition
ensures that all source monomials occur in the forward-shift array. -/
def OrbitOperator.check (o : OrbitOperator) (recRows : List (List ℤ)) : Bool :=
  recRows.length == o.order+1 &&
  (List.range o.differential.length).all (fun k => ((o.differential.getD k []).zipIdx).all fun z =>
    z.1 == 0 || ((0:ℤ) ≤ o.exponent z.2 k && o.exponent z.2 k ≤ (o.order:ℤ))) &&
  (List.range (o.order+1)).all fun j =>
    pIsZero (psub (weightedRow o.differential.length (o.entry j) (basis o.kind j)) (recRows.getD j []))

theorem table22 : operator22.check rec22 = true := by native_decide
theorem table31 : operator31.check rec31 = true := by native_decide
theorem table211 : operator211.check rec211 = true := by native_decide

private theorem table_row (o : OrbitOperator) (rows : List (List ℤ)) (hcheck : o.check rows=true)
    (j : Fin (o.order+1)) (n : ℕ) :
    evalRow (rows.getD j []) n = ∑ k : Fin o.differential.length,
      o.entry j k * evalRow (basis o.kind j k) n := by
  apply checked_weightedRow
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcheck).2 _ (List.mem_range.mpr j.isLt)

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]

omit [CharZero K] in
private theorem eval_falling (j k : ℕ) (n : ℕ) :
    ((evalRow (falling j k) n : ℤ):K) = rising ((n:ℤ)+j-k) k := by
  induction k with
  | zero => simp [falling, evalRow, rising]
  | succ k ih =>
    rw [falling, Mellin.eval_mul, Int.cast_mul, ih]
    simp only [rising, prod_range_succ']
    simp only [evalRow, List.foldr_cons, List.foldr_nil, mul_zero, add_zero, mul_one,
      Int.cast_add, Int.cast_sub, Int.cast_natCast, Nat.cast_succ]
    simp only [Nat.cast_zero, add_zero]
    conv_rhs => rw [mul_comm]
    congr 1
    · ring
    · apply prod_congr rfl
      intro i _
      push_cast
      ring

/-- Differential certificate in the source's Euler or ordinary derivative convention.
This simply orders the monomials by the forward shift they generate. -/
def OrbitOperator.exactOn (o : OrbitOperator) (P : ClosedPeriod K A) (φ : A) : Prop :=
  ∃ x y : A, (∑ j : Fin (o.order+1), ∑ k : Fin o.differential.length,
      (o.entry j k:A) * (((P.t^(o.exponent j k):Aˣ):A) *
        (if o.kind = .ordinary then (dt P)^[k.val] φ else P.theta^[k.val] φ))) = P.dx x+P.dy y

omit [CharZero K] in
theorem OrbitOperator.moment_rec (o : OrbitOperator) (rows : List (List ℤ)) (hc : o.check rows=true)
    (P : ClosedPeriod K A) (φ : A) (hf : o.exactOn P φ) (n : ℕ) :
    ∑ j : Fin (o.order+1), (evalRow (rows.getD j []) n : K)*moment P (n+j.val) φ = 0 := by
  obtain ⟨x,y,he⟩ := hf
  have h := congrArg (moment P ((n:ℤ)+o.offset)) he
  simp only [moment_sum, moment_coeff, moment_divergence] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [table_row o rows hc j n, Int.cast_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  by_cases ho : o.kind = .ordinary
  · simp only [OrbitOperator.exponent, ho, if_true,
      show (n:ℤ)+o.offset-((o.offset:ℤ)+k.val-j.val)=n+j.val-k.val by omega,
      moment_dt_iter, show (n:ℤ)+j.val-k.val+k.val = n+j.val by omega,
      basis, Int.cast_mul, eval_falling]
    ring
  · cases hk : o.kind with
    | ordinary => contradiction
    | euler =>
      simp only [OrbitOperator.exponent, hk, reduceCtorEq, if_false, add_zero,
        show (n:ℤ)+o.offset-((o.offset:ℤ)-j.val)=n+j.val by omega,
        moment_theta_iter, basis, Int.cast_mul, eval_power]
      simp [evalRow, add_comm, mul_assoc]

/-- The realization still required from the geometry is the closed period for the chosen
amplitude, with the actual tabulated differential identity and its transverse primitives. -/
structure OrbitModel (o : OrbitOperator) (c : ℕ → ℂ) where
  Carrier : Type
  [ringInst : CommRing Carrier]
  [algInst : Algebra ℂ Carrier]
  period : ClosedPeriod ℂ Carrier
  amplitude : Carrier
  agrees : ∀ n : ℕ, 1 ≤ n → c n = moment period n amplitude
  certificate : o.exactOn period amplitude

theorem OrbitModel.positive {o : OrbitOperator} {c : ℕ → ℂ} (M : OrbitModel o c)
    (rows : List (List ℤ)) (hc : o.check rows=true) : PositiveRec rows c := by
  let _ := M.ringInst
  let _ := M.algInst
  intro n hn
  have shape : rows.length=o.order+1 := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  rw [shape, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => (evalRow (rows.getD j []) n : ℚ) • c (n+j))]
  have h := o.moment_rec rows hc M.period M.amplitude M.certificate n
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [M.agrees _ (by omega)]
  simp [Algebra.smul_def]

end P10_A264947.Mellin
