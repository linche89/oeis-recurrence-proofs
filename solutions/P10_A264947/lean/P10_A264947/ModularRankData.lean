import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.List.FinRange

/-! Executable fraction-free rank of a dense modular table. -/
namespace P10_A264947.ModularRank

abbrev Table (n : ℕ) := Vector (Vector ℕ n) n

def cross (p a b c d : ℕ) := ((a*b%p+p)-c*d%p)%p

def eliminate (p : ℕ) {n : ℕ} (A : Table (n+1)) : Table n :=
  Vector.ofFn fun i => Vector.ofFn fun j => cross p A[0][0] A[i.val+1][j.val+1] A[i.val+1][0] A[0][j.val+1]

def exchange {n : ℕ} (A : Table (n+1)) (i j : Fin (n+1)) : Table (n+1) :=
  Vector.ofFn fun a => Vector.ofFn fun b => A[(Equiv.swap 0 i a).val][(Equiv.swap 0 j b).val]

def positions (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)

def pivot (p : ℕ) {n : ℕ} (A : Table n) : Option (Fin n × Fin n) :=
  (positions n).find? fun ij => A[ij.1.val][ij.2.val] % p != 0

def rank (p : ℕ) : (n : ℕ) → Table n → ℕ
  | 0, _ => 0
  | n+1, A =>
    if A[0][0] % p ≠ 0 then rank p n (eliminate p A) + 1 else
    match pivot p A with
    | none => 0
    | some (i,j) => rank p n (eliminate p (exchange A i j)) + 1

end P10_A264947.ModularRank
