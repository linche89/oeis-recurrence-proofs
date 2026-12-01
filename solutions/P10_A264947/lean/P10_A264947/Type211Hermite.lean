import P10_A264947.Type211Connection

/-! Rational representatives of the original type-211 Hermite basis in z,t. -/
namespace P10_A264947.Type211.Hermite
open Grid Connection

open Lean Elab Term in
elab "type211_forms%" names:str : term => do
  let some dir := (System.FilePath.mk (← readThe Lean.Core.Context).fileName).parent
    | throwError "missing source directory"
  let script := dir / ".." / ".." / "code" / "lean_gen" / "read_type211_forms.py"
  let arguments := #[script.toString] ++ (names.getString.splitOn " ").toArray
  let out ← IO.Process.output { cmd := "python", args := arguments }
  if out.exitCode != 0 then throwError "type-211 Hermite reader failed: {out.stderr}"
  return mkStrLit out.stdout

scoped instance : Add Expr := ⟨Expr.add⟩
scoped instance : Mul Expr := ⟨Expr.mul⟩
scoped instance : Neg Expr := ⟨Expr.neg⟩
scoped instance : Sub Expr := ⟨fun p q => p + -q⟩
scoped instance : Pow Expr ℕ := ⟨Expr.pow⟩
scoped instance (n : ℕ) : OfNat Expr n := ⟨.const n⟩

section
variable {R : Type*} [CommRing R] (v : Axis → R)
@[simp] theorem eval_add (p q : Expr) : (p+q).eval v = p.eval v + q.eval v := rfl
@[simp] theorem eval_mul (p q : Expr) : (p*q).eval v = p.eval v * q.eval v := rfl
@[simp] theorem eval_sub (p q : Expr) : (p-q).eval v = p.eval v - q.eval v :=
  (sub_eq_add_neg _ _).symm
@[simp] theorem eval_pow (p : Expr) (k : ℕ) : (p^k).eval v = p.eval v ^ k := rfl
@[simp] theorem eval_nat (n : ℕ) : (OfNat.ofNat n : Expr).eval v = (n:R) := by
  change ((n:ℤ):R) = n
  exact Int.cast_natCast _
end

def x : Expr := .var .X
def z : Expr := .var .y
def t : Expr := .var .t

private def tPoly (str : String) : Expr :=
  (str.splitOn ",").foldr (fun c acc => .const c.toInt! + t*acc) 0
private def polynomial (str : String) : Expr :=
  ((str.trimAscii.toString).splitOn ";").foldr (fun c acc => tPoly c + z*acc) 0

def readScalar (str : String) := tPoly str.trimAscii.toString

structure Form where
  coeffs : Fin 3 → Expr
  den : Expr
  pole : ℕ

def formData (str : String) := ((str.splitOn "\n").filter (·.trimAscii.toString != "")).toArray

def readForm (rows : Array String) (i pole : ℕ) : Form :=
  ⟨fun j => polynomial rows[4*i+1+j.val]!, polynomial rows[4*i]!, pole⟩

def Form.pack (f : Form) : Expr := f.coeffs 0 + x*(f.coeffs 1 + x*f.coeffs 2)

def Form.value {R : Type*} [Field R] (v : Axis → R) (f : Form) :=
  f.pack.eval v / (f.den.eval v * (poleProduct.eval v)^f.pole)

def connectionProduct (a : Fin 2) (f : Form) : Expr :=
  f.coeffs 0*numerator a 0 + f.coeffs 1*numerator a 1 + f.coeffs 2*numerator a 2

def zNum (f : Form) : Expr :=
  scale 0 * (f.pack.differentiate .y*poleProduct -
    .const f.pole*f.pack*poleProduct.differentiate .y) + connectionProduct 0 f

def zCovariant {R : Type*} [Field R] (v : Axis → R) (f : Form) :=
  (zNum f).eval v / (f.den.eval v * (scale 0).eval v * poleProduct.eval v^(f.pole+1))

def tNum (f : Form) : Expr :=
  let N := f.pack
  let d := f.den
  scale 1 * ((N.differentiate .t*d - N*d.differentiate .t)*poleProduct -
    .const f.pole*N*d*poleProduct.differentiate .t) + d*connectionProduct 1 f

def tCovariant {R : Type*} [Field R] (v : Axis → R) (f : Form) :=
  (tNum f).eval v / (f.den.eval v^2 * (scale 1).eval v * poleProduct.eval v^(f.pole+1))

end P10_A264947.Type211.Hermite
