import P10_A264947.Type31HermiteRows
import P10_A264947.MellinOperators
import Mathlib.Algebra.BigOperators.Field

/-! The twenty-six terms at the end of the type-31 Hermite certificate. -/
namespace P10_A264947.Type31.Hermite
open Grid Type211.Hermite

private def rows := formData (type31_forms% "f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 --terminal")
private def atRow (i : ℕ) := readScalar rows[i]!
def terminalDen := atRow 0
def terminalWeight (i : ℕ) := atRow (1+i)
def relNum (i : ℕ) := atRow (27+2*i)
def relDen (i : ℕ) := atRow (28+2*i)

def operatorCoeff (k : ℕ) : Expr :=
  ((Mellin.operator31.differential.getD k []).foldr (fun c p => Expr.const c + Type31.t*p) 0)

def basisIndex (k : Fin 9) : Fin 3 := if k.val<5 then 0 else if k.val<8 then 1 else 2
def basisPower (k : Fin 9) := if k.val<5 then k.val else if k.val<8 then k.val-5 else 0

def terminalBasis (k : Fin 9) : Expr :=
  let i := basisIndex k
  let p := Type31.r^(basisPower k)
  p.differentiate .y*Type31.x^i.val*model.den 0 + p*model.numerator 0 i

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

def terminalResidual := exprSum 17 (fun k => terminalWeight k.val*(reducedForm k.val).pack) +
    exprSum 9 (fun k => terminalWeight (17+k.val)*terminalBasis k)

private theorem checks :
    terminalResidual.tidy.normZero = true ∧
    (∀ k : Fin 17, ((terminalWeight k.val*(reducedForm k.val).den -
      terminalDen*operatorCoeff k.val).tidy.normZero = true)) ∧
    (∀ k : Fin 17, ((relNum k.val*operatorCoeff 16 -
      relDen k.val*operatorCoeff k.val).tidy.normZero=true)) ∧
    (∀ j : Fin 9, ((terminalWeight (17+j.val)*relDen (17+j.val)*model.scale 0 -
      terminalDen*operatorCoeff 16*relNum (17+j.val)).tidy.normZero=true)) := by
  native_decide

private theorem checked_eq {R : Type*} [CommRing R] (v : Axis → R) (p q : Expr)
    (h : (p-q).tidy.normZero=true) : p.eval v=q.eval v := by
  have e := Expr.normZero_sound _ h v
  simpa only [Expr.eval_tidy,eval_sub,sub_eq_zero] using e

theorem terminal_operator_normalization {R : Type*} [CommRing R] (v : Axis → R) (k : Fin 17) :
    (relNum k.val).eval v*(operatorCoeff 16).eval v =
      (relDen k.val).eval v*(operatorCoeff k.val).eval v :=
  checked_eq v _ _ (checks.2.2.1 k)

theorem terminal_identity {R : Type*} [Field R] (v : Axis → R)
    (hL : terminalDen.eval v ≠ 0) (hG : model.pole.eval v≠0) (hw : (model.scale 0).eval v≠0)
    (hf : ∀ k : Fin 17, (reducedForm k.val).den.eval v≠0)
    (hr : ∀ j : Fin 9, (relDen (17+j.val)).eval v≠0) :
    (∑ k : Fin 17, (operatorCoeff k.val).eval v*model.value (reducedForm k.val) v) +
      (∑ j : Fin 9, ((operatorCoeff 16).eval v*(relNum (17+j.val)).eval v /
        (relDen (17+j.val)).eval v) * ((terminalBasis j).eval v / (model.den 0).eval v)) = 0 := by
  have he := Expr.normZero_sound _ checks.1 v
  rw [Expr.eval_tidy] at he
  change (exprSum 17 _).eval v + (exprSum 9 _).eval v = 0 at he
  simp only [eval_sum,eval_mul] at he
  have hz := congrArg (fun w : R => w/(terminalDen.eval v*model.pole.eval v)) he
  rw [zero_div,add_div,Finset.sum_div,Finset.sum_div] at hz
  rw [← hz]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro k _
    have eq := checked_eq v _ _ (checks.2.1 k)
    simp only [eval_mul] at eq
    rw [Elliptic.Connection.value,show (reducedForm k.val).pole=1 from rfl,pow_one]
    field_simp [hf k,hL,hG]
    linear_combination -(reducedForm k.val).pack.eval v * eq
  · apply Finset.sum_congr rfl
    intro j _
    have eq := checked_eq v _ _ (checks.2.2.2 j)
    simp only [eval_mul] at eq
    rw [show (model.den 0).eval v = (model.scale 0).eval v*model.pole.eval v from rfl]
    field_simp [hL,hG,hw,hr j]
    linear_combination -(terminalBasis j).eval v * eq

end P10_A264947.Type31.Hermite
