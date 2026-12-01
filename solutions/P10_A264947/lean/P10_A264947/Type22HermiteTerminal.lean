import P10_A264947.Type22HermiteRows
import P10_A264947.MellinOperators
import Mathlib.Algebra.BigOperators.Field

/-! The thirteen terms at the end of the type-22 Hermite certificate. -/
namespace P10_A264947.Type22.Hermite
open Grid
open scoped Type211.Hermite

private def rows := formData (type22_forms% "f0 f1 f2 f3 f4 f5 f6 --terminal")
private def atRow (i : ℕ) := readScalar rows[i]!
def terminalDen := atRow 0
def terminalWeight (i : ℕ) := atRow (1+i)
def relNum (i : ℕ) := atRow (14+2*i)
def relDen (i : ℕ) := atRow (15+2*i)

/-- The order-six ordinary differential operator in the original Hermite
certificate, before conversion to the separate compressed Euler operator. -/
def ordinary22 : Mellin.OrbitOperator :=
  ⟨.ordinary,58,60,((Lean.Json.parse (include_str "../../certificates/research/continuation_10_14/spectral22/orbit22_operator.json")).bind
    (fun obj => obj.getObjValAs? (List (List ℤ)) "coefficients")).toOption.getD []⟩

def operatorCoeff (k : ℕ) : Expr :=
  ((ordinary22.differential.getD k []).foldr (fun c p => Expr.const c + t*p) 0)

def basisIndex (k : Fin 6) : Fin 3 := if k.val<3 then 0 else if k.val<5 then 1 else 2
def basisPower (k : Fin 6) := if k.val<3 then k.val else if k.val<5 then k.val-3 else 0

def terminalBasis (k : Fin 6) : Expr :=
  let i := basisIndex k
  let p := z^(basisPower k)
  p.differentiate .y*x^i.val*denominator 0 + p*numerator 0 i

private def exprSum : (n : ℕ) → (Fin n → Expr) → Expr
  | 0, _ => 0
  | n+1, f => f 0 + exprSum n (fun j => f j.succ)

private theorem eval_sum {R : Type*} [CommRing R] (v : Axis → R) (n : ℕ) (f : Fin n → Expr) :
    (exprSum n f).eval v = ∑ k, (f k).eval v := by
  induction n with
  | zero => simp [exprSum,Expr.eval]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact congrArg ((f 0).eval v + ·) (ih _)

def terminalResidual := exprSum 7 (fun k => terminalWeight k.val*(reducedForm k.val).pack) +
    exprSum 6 (fun k => terminalWeight (7+k.val)*terminalBasis k)

private theorem checks :
    terminalResidual.tidy.normZero = true ∧
    (∀ k : Fin 7, ((terminalWeight k.val*(reducedForm k.val).den -
      terminalDen*operatorCoeff k.val).tidy.normZero = true)) ∧
    (∀ k : Fin 7, ((relNum k.val*operatorCoeff 6 -
      relDen k.val*operatorCoeff k.val).tidy.normZero=true)) ∧
    (∀ j : Fin 6, ((terminalWeight (7+j.val)*relDen (7+j.val)*scale 0 -
      terminalDen*operatorCoeff 6*relNum (7+j.val)).tidy.normZero=true)) := by
  native_decide

private theorem checked_eq {R : Type*} [CommRing R] (v : Axis → R) (p q : Expr)
    (h : (p-q).tidy.normZero=true) : p.eval v=q.eval v := by
  have e := Expr.normZero_sound _ h v
  simpa only [Expr.eval_tidy,eval_sub,sub_eq_zero] using e

theorem terminal_operator_normalization {R : Type*} [CommRing R] (v : Axis → R) (k : Fin 7) :
    (relNum k.val).eval v*(operatorCoeff 6).eval v =
      (relDen k.val).eval v*(operatorCoeff k.val).eval v :=
  checked_eq v _ _ (checks.2.2.1 k)

theorem terminal_identity {R : Type*} [Field R] (v : Axis → R)
    (hL : terminalDen.eval v ≠ 0) (hG : poleProduct.eval v≠0) (hw : (scale 0).eval v≠0)
    (hf : ∀ k : Fin 7, (reducedForm k.val).den.eval v≠0)
    (hr : ∀ j : Fin 6, (relDen (7+j.val)).eval v≠0) :
    (∑ k : Fin 7, (operatorCoeff k.val).eval v*(reducedForm k.val).value v) +
      (∑ j : Fin 6, ((operatorCoeff 6).eval v*(relNum (7+j.val)).eval v /
        (relDen (7+j.val)).eval v) * ((terminalBasis j).eval v / (denominator 0).eval v)) = 0 := by
  have he := Expr.normZero_sound _ checks.1 v
  rw [Expr.eval_tidy] at he
  change (exprSum 7 _).eval v + (exprSum 6 _).eval v = 0 at he
  simp only [eval_sum,eval_mul] at he
  have hz := congrArg (fun w : R => w/(terminalDen.eval v*poleProduct.eval v)) he
  rw [zero_div,add_div,Finset.sum_div,Finset.sum_div] at hz
  rw [← hz]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro k _
    have eq := checked_eq v _ _ (checks.2.1 k)
    simp only [eval_mul] at eq
    rw [Form.value,reducedForm_pole,pow_one]
    field_simp [hf k,hL,hG]
    linear_combination -(reducedForm k.val).pack.eval v * eq
  · apply Finset.sum_congr rfl
    intro j _
    have eq := checked_eq v _ _ (checks.2.2.2 j)
    simp only [eval_mul] at eq
    rw [show (denominator 0).eval v = (scale 0).eval v*poleProduct.eval v from rfl]
    field_simp [hL,hG,hw,hr j]
    linear_combination -(terminalBasis j).eval v * eq

end P10_A264947.Type22.Hermite
