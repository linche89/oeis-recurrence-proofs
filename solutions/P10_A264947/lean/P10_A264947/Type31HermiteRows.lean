import P10_A264947.EllipticHermite
import P10_A264947.Type31Chart

namespace P10_A264947.Type31.Hermite
open Grid Type211.Hermite

open Lean Elab Term in
elab "type31_forms%" names:str : term => do
  let some dir := (System.FilePath.mk (← readThe Lean.Core.Context).fileName).parent
    | throwError "missing source directory"
  let script := dir / ".." / ".." / "code" / "lean_gen" / "read_type31_forms.py"
  let args := #[script.toString] ++ (names.getString.splitOn " ").toArray
  let out ← IO.Process.output {cmd := "python", args := args}
  if out.exitCode != 0 then throwError "type-31 Hermite reader failed: {out.stderr}"
  return mkStrLit out.stdout

private def initial := formData (type31_forms% "binit")
private def c0 := formData (type31_forms% "f0 b0 f1 b1 f2 b2 f3 b3 f4 --weights")
private def c4 := formData (type31_forms% "f4 b4 f5 b5 f6 b6 f7 b7 f8 --weights")
private def c8 := formData (type31_forms% "f8 b8 f9 b9 f10 b10 f11 b11 f12 --weights")
private def c12 := formData (type31_forms% "f12 b12 f13 b13 f14 b14 f15 b15 f16 --weights")

private def chunk (k : ℕ) := if k<4 then c0 else if k<8 then c4 else if k<12 then c8 else c12
private def offset (k : ℕ) := k - 4*min (k/4) 3

def binit := readForm initial 0 2
def reducedForm (k : ℕ) := readForm (chunk k) (2*offset k) 1
def primitiveForm (k : ℕ) := readForm (chunk k) (2*offset k+1) 1
def weight (k j : ℕ) := readScalar (chunk k)[36+5*offset k+j]!
def stepChecks (k : ℕ) := model.stepCheck (reducedForm k) (reducedForm (k+1))
  (primitiveForm k) (weight k)

theorem reduction_of_check {R : Type*} [Field R] (v : Axis → R) (k : ℕ) (hc : stepChecks k=true)
    (hw : (model.scale 0).eval v≠0) (hg : model.pole.eval v≠0)
    (hf : (reducedForm k).den.eval v≠0) (hn : (reducedForm (k+1)).den.eval v≠0)
    (hb : (primitiveForm k).den.eval v≠0) :
    model.ordinary (reducedForm k) v = model.value (reducedForm (k+1)) v +
      model.transverse (primitiveForm k) v :=
  model.step v _ _ _ _ hc rfl rfl rfl hw hw hg hf hn hb

end P10_A264947.Type31.Hermite
