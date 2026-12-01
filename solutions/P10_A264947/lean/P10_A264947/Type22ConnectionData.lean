import P10_A264947.Type22Chart
import P10_A264947.Type211Amplitude
import P10_A264947.Type211Hermite

/-! The type-22 elliptic chart, in the original X,y,t coordinates. Its integral
discriminant polynomial is 16Δ; the amplitudes use 16N² and the denominator 16(y−4)²H. -/
namespace P10_A264947.Type22
open Grid
open scoped Type211.Hermite
open Type211.Hermite (eval_add eval_mul eval_sub eval_pow eval_nat)
open Lean Elab Term in
elab "type22_connections%" : term => do
  let some dir := (System.FilePath.mk (← readThe Lean.Core.Context).fileName).parent
    | throwError "missing source directory"
  let script := dir / ".." / ".." / "code" / "lean_gen" / "read_type22_connection.py"
  let out ← IO.Process.output { cmd := "python", args := #[script.toString] }
  if out.exitCode != 0 then throwError "type-22 connection reader failed: {out.stderr}"
  return mkStrLit out.stdout

private def monomial (s : String) : Expr :=
  let a := s.splitOn ","
  .mul (.const ((a.getD 0 "").toInt!))
    (.mul (.pow (.var .X) ((a.getD 1 "").toNat!))
      (.mul (.pow (.var .y) ((a.getD 2 "").toNat!)) (.pow (.var .t) ((a.getD 3 "").toNat!))))

private def data : Array Expr :=
  ((((type22_connections% : String).splitOn "\n").filter (·.trimAscii.toString != "")).map fun row =>
    (row.trimAscii.toString.splitOn " ").foldl (fun acc term => .add acc (monomial term)) (.const 0)).toArray


def x : Expr := .var .X
def y : Expr := .var .y
def t : Expr := .var .t
def coeff (i : ℕ) := data[i]!
def quarticExpr (k : ℕ) := coeff k + x*(coeff (k+1)+x*(coeff (k+2)+x*(coeff (k+3)+x*coeff (k+4))))
def delta := quarticExpr 0
def ampNum := quarticExpr 5
def ampDen := coeff 10
def poleProduct := coeff 11
def scale (a : Fin 2) : Expr := if a=0 then 2 else 4
def denominator (a : Fin 2) : Expr := scale a * poleProduct
def numerator (a : Fin 2) (i : Fin 3) : Expr := coeff (12+2*(3*a.val+i.val))
def primitive (a : Fin 2) (i : Fin 3) : Expr := coeff (13+2*(3*a.val+i.val))
def direction (a : Fin 2) := if a=0 then Axis.y else Axis.t

private def NN : Expr := -(-4*x^2*y+2*x*t*y^2-12*x*t*y-2*x*y^2-4*x*y+
    3*t^2*y-16*t^2+4*t*y^2-30*t*y+32*t-4*y^2+11*y-16)
private def JJ : Expr := -108*x^2*t^2*y+108*x*t^2*y-18*x*t*y^2+36*x*t*y+2*x*y^2+
    1296*t^3+297*t^2*y-288*t^2+36*t*y^2-90*t*y+16*t-4*y^2+y
private def HH : Expr := (1+3*t)^2+2*(1-3*t)*y
private def BB : Expr := (9*t^2-10*t+1)*y^2+(-96*t^2+32*t)*y+256*t^2
private def GG : Expr := y*(y-4)*(y+12*t)*HH*BB*t*(t-1)*(9*t-1)

private theorem chart_checks :
    [(delta-NN*JJ), (ampNum-NN^2), (ampDen-16*(y-4)^2*HH),
      (poleProduct-GG), (coeff 4+432*y^2*t^2)].all (fun p => p.tidy.normZero) = true := by
  native_decide

private theorem checked_eq {R : Type*} [CommRing R] (v : Axis → R) (p q : Expr)
    (h : (p-q).tidy.normZero=true) : p.eval v=q.eval v := by
  have e := Expr.normZero_sound _ h v
  simpa only [Expr.eval_tidy,eval_sub,sub_eq_zero] using e

/-- Exact chart data read by the elliptic-certificate verifier, compared with the
previously proved original spectral coordinates. -/
theorem chart_values (v : Axis → ℂ) :
    delta.eval v = 16*Type22Chart.delta (v .X) (v .y) (v .t) ∧
    ampNum.eval v = (4*Type22Chart.N (v .X) (v .y) (v .t))^2 ∧
    ampDen.eval v = 16*(v .y-4)^2*Type22Chart.H (v .y) (v .t) ∧
    poleProduct.eval v = 9*Type22Chart.hermiteDenominator (v .y) (v .t) := by
  have ch := chart_checks
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at ch
  rw [checked_eq v _ _ ch.1,checked_eq v _ _ ch.2.1,checked_eq v _ _ ch.2.2.1,
    checked_eq v _ _ ch.2.2.2.1]
  simp only [NN,JJ,HH,BB,GG,eval_add,eval_mul,eval_sub,eval_pow,eval_nat,
    x,y,t,Expr.eval,Type22Chart.delta,Type22Chart.N,Type22Chart.J,Type22Chart.H,
    Type22Chart.Bp,Type22Chart.hermiteDenominator]
  push_cast
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem leading {R : Type*} [Field R] [CharZero R] (v : Axis → R) :
    (coeff 4).eval v = -432*(v .y)^2*(v .t)^2 := by
  have h := chart_checks
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at h
  have e := Expr.normZero_sound _ h.2.2.2.2 v
  simp only [Expr.eval_tidy,eval_add,eval_mul,eval_pow,eval_nat,y,t,Expr.eval] at e
  linear_combination e

end P10_A264947.Type22
