import P10_A264947.Type22Connection

/-! Rational representatives of the original type-22 Hermite basis in y,t. -/
namespace P10_A264947.Type22.Hermite
open Grid

open Lean Elab Term in
elab "type22_forms%" names:str : term => do
  let some dir := (System.FilePath.mk (← readThe Lean.Core.Context).fileName).parent
    | throwError "missing source directory"
  let script := dir / ".." / ".." / "code" / "lean_gen" / "read_type22_forms.py"
  let arguments := #[script.toString] ++ (names.getString.splitOn " ").toArray
  let out ← IO.Process.output { cmd := "python", args := arguments }
  if out.exitCode != 0 then throwError "type-22 Hermite reader failed: {out.stderr}"
  return mkStrLit out.stdout

open scoped Type211.Hermite
export Type211.Hermite (eval_add eval_mul eval_sub eval_pow eval_nat formData readScalar)
structure Form where
  coeffs : Fin 3 → Expr
  den : Expr
  pole : ℕ

def readForm (rows : Array String) (i pole : ℕ) : Form :=
  let f := Type211.Hermite.readForm rows i pole
  ⟨f.coeffs,f.den,pole⟩
abbrev z := Type22.y
def Form.pack (f : Form) : Expr := f.coeffs 0 + x*(f.coeffs 1+x*f.coeffs 2)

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

end P10_A264947.Type22.Hermite
