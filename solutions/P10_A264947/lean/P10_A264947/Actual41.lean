import Lean.Elab.Term
import P10_A264947.Defs
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The expanded order-41 operator from Appendix B. Its 35,490 integers are embedded
at elaboration from the hash-pinned compressed archive. The Python reader only decodes
data. The computations and proofs below run in Lean. -/
namespace P10_A264947.Actual41

open Lean Elab Term in
elab "a264947_archive% " name:str : term => do
  let some dir := (System.FilePath.mk (← readThe Lean.Core.Context).fileName).parent
    | throwError "missing source directory"
  let script := dir / ".." / ".." / "code" / "lean_gen" / "read_actual41.py"
  let out ← IO.Process.output { cmd := "python", args := #[script.toString, name.getString] }
  if out.exitCode != 0 then throwError "coefficient reader failed: {out.stderr}"
  return mkStrLit out.stdout

private def tableText : String := a264947_archive% "actual41"

/-- Row `j` contains the coefficients of `p_j`, constant term first. -/
def parseTable (s : String) : List (List ℤ) :=
  ((s.splitOn "\n").filter (· != "")).map fun line =>
    (line.trimAscii.toString.splitOn ",").map String.toInt!

def rows : List (List ℤ) := parseTable tableText

def evalRow (cs : List ℤ) (x : ℤ) : ℤ :=
  cs.foldr (fun c v => c + x * v) 0

def residual (u : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((List.range 42).map fun j => evalRow (rows.getD j []) n * u (n+j)).sum

/-- The all-positive-index statement of Appendix B for the literal array count. -/
def CountRecurrence : Prop := ∀ n : ℕ, 1 ≤ n → residual (fun k => (a k : ℤ)) n = 0

theorem table_shape : rows.length = 42 ∧ (rows.all (·.length == 845)) = true := by
  native_decide

/-- The archive has 35,486 nonzero entries, a nonzero degree-844 term in the
leading row, and maximum absolute coefficient of bit length 5,101. -/
theorem coefficient_statistics :
    (rows.map (fun cs => cs.countP (· != 0))).sum = 35486 ∧
    ((rows.getD 41 []).getD 844 0) ≠ 0 ∧
    rows.foldl (fun b cs => cs.foldl (fun k c => max k c.natAbs.log2) b) 0 = 5100 := by
  native_decide

private def addRows : List ℤ → List ℤ → List ℤ
  | [], ds => ds
  | cs, [] => cs
  | c :: cs, d :: ds => (c + d) :: addRows cs ds

private theorem eval_addRows (cs ds : List ℤ) (x : ℤ) :
    evalRow (addRows cs ds) x = evalRow cs x + evalRow ds x := by
  induction cs generalizing ds with
  | nil => simp [addRows, evalRow]
  | cons c cs ih =>
    cases ds with
    | nil => simp [addRows, evalRow]
    | cons d ds =>
      change (c+d) + x * evalRow (addRows cs ds) x =
        (c + x * evalRow cs x) + (d + x * evalRow ds x)
      rw [ih]
      ring

private theorem eval_scale (cs : List ℤ) (x t : ℤ) :
    evalRow (cs.map (· * t)) x = evalRow cs x * t := by
  induction cs with
  | nil => simp [evalRow]
  | cons c cs ih =>
    change c*t + x * evalRow (cs.map (· * t)) x = (c + x * evalRow cs x) * t
    rw [ih]
    ring

private def geometricRow (indices : List ℕ) : List ℤ :=
  indices.foldr (fun j acc => addRows ((rows.getD j []).map (· * (-3 : ℤ)^j)) acc) []

private theorem geometricRow_eval (indices : List ℕ) (x : ℤ) :
    evalRow (geometricRow indices) x =
    (indices.map fun j => evalRow (rows.getD j []) x * (-3 : ℤ)^j).sum := by
  induction indices with
  | nil => rfl
  | cons j js ih =>
    simpa [geometricRow, eval_addRows, eval_scale] using
      congrArg (evalRow (rows.getD j []) x * (-3 : ℤ)^j + ·) ih

private theorem geometric_zero :
    geometricRow (List.range 42) = List.replicate 845 (0 : ℤ) := by native_decide

private theorem eval_zeros (n : ℕ) (x : ℤ) : evalRow (List.replicate n 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change 0 + x * evalRow (List.replicate k 0) x = 0
    simp [ih]

/-- Exact divisibility by the geometric component's shift operator `S + 3`,
expressed as annihilation of `(-3)^n` by the full published table for every index. -/
theorem geometric_residual (n : ℕ) : residual (fun k => (-3 : ℤ)^k) n = 0 := by
  have h := geometricRow_eval (List.range 42) (n : ℤ)
  rw [geometric_zero, eval_zeros] at h
  unfold residual
  simp_rw [pow_add, mul_left_comm (evalRow _ _) ((-3 : ℤ)^n)]
  rw [List.sum_map_mul_left, ← h, mul_zero]

private def prefixText : String :=
  include_str "../../certificates/independent_a264947_n1_80_exact.txt"

/-- The independently computed prefix, with the empty array at index zero. -/
def prefixCounts : Array ℤ :=
  #[1] ++ (((prefixText.splitOn "\n").filter (·.trimAscii.toString != "")).map fun line =>
    ((line.trimAscii.toString.splitOn " ").getD 1 "").toInt!).toArray

/-- All forty available residuals vanish, including the eight initial observations
used in the short proof. The argument indexes the supplied prefix, not a brute-force count. -/
theorem prefix_residual (i : Fin 40) : residual (fun k => prefixCounts[k]!) i = 0 := by
  revert i
  native_decide

private def addLinear (b carry : ℤ) : List ℤ → List ℤ
  | [] => [carry]
  | c :: cs => (carry + b * c) :: addLinear b c cs

/-- Coefficients of the translation `p(X + b)` by Horner's rule. -/
def translate (b : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => addLinear b c (translate b cs)

private theorem eval_addLinear (b carry x : ℤ) (cs : List ℤ) :
    evalRow (addLinear b carry cs) x = carry + (x + b) * evalRow cs x := by
  induction cs generalizing carry with
  | nil => simp [addLinear, evalRow]
  | cons c cs ih =>
    change (carry + b*c) + x * evalRow (addLinear b c cs) x =
      carry + (x+b) * (c + x * evalRow cs x)
    rw [ih]
    ring

theorem eval_translate (b x : ℤ) (cs : List ℤ) :
    evalRow (translate b cs) x = evalRow cs (x+b) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change evalRow (addLinear b c (translate b cs)) x = c + (x+b) * evalRow cs (x+b)
    rw [eval_addLinear, ih]

theorem eval_nonneg (x : ℤ) (hx : 0 ≤ x) (cs : List ℤ)
    (h : ∀ c ∈ cs, 0 < c) : 0 ≤ evalRow cs x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact add_nonneg (h c (by simp)).le (mul_nonneg hx (ih (fun k hk => h k (by simp [hk]))))

def leading : List ℤ := rows.getD 41 []

private theorem lead_small : ∀ n : Fin 5000, evalRow leading n ≠ 0 := by native_decide

private theorem lead_shift :
    (translate 5000 leading).isEmpty = false ∧
    ((translate 5000 leading).all (· > 0)) = true := by native_decide

/-- The published coefficient of `a(n+41)` never vanishes at a nonnegative integer. -/
theorem leading_ne_zero (n : ℕ) : evalRow leading n ≠ 0 := by
  by_cases h : n < 5000
  · exact lead_small ⟨n, h⟩
  let x : ℤ := (n : ℤ) - 5000
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hn : (n : ℤ) = x + 5000 := by dsimp [x]; ring
  rw [hn, ← eval_translate]
  have hs := lead_shift
  cases he : translate 5000 leading with
  | nil => simp [he] at hs
  | cons c cs =>
    rw [he] at hs
    have hp : ∀ k ∈ c :: cs, 0 < k := by simpa using hs.2
    exact ne_of_gt (add_pos_of_pos_of_nonneg (hp c (by simp)) (mul_nonneg hx
      (eval_nonneg x hx cs (fun k hk => hp k (by simp [hk])))))

/-- The first 41 values on a ray uniquely determine a solution of this particular
recurrence. Taking `start = 1` gives the uniqueness assertion of Appendix B. -/
theorem unique_from_initial (start : ℕ) (u v : ℕ → ℤ)
    (hu : ∀ n ≥ start, residual u n = 0) (hv : ∀ n ≥ start, residual v n = 0)
    (initial : ∀ m < 41, u (start+m) = v (start+m)) :
    ∀ m, u (start+m) = v (start+m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m < 41
    · exact initial m small
    let n := start + (m-41)
    have hn : start ≤ n := by dsimp [n]; omega
    have last : n + 41 = start + m := by dsimp [n]; omega
    have prev : (List.range 41).map (fun j => evalRow (rows.getD j []) n * u (n+j)) =
        (List.range 41).map (fun j => evalRow (rows.getD j []) n * v (n+j)) := by
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      have he := ih (m-41+j) (by omega)
      have hidx : n+j = start+(m-41+j) := by dsimp [n]; omega
      rw [hidx, he]
    have he := (hu n hn).trans (hv n hn).symm
    unfold residual at he
    rw [show List.range 42 = List.range 41 ++ [41] from List.range_succ] at he
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, prev, last, add_right_inj] at he
    exact mul_left_cancel₀ (leading_ne_zero n) he

end P10_A264947.Actual41
