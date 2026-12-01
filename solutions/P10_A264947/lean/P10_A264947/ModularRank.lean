import P10_A264947.ModularRankData
import P10_A264947.RankPivot
import Mathlib.Data.ZMod.Basic

/-! Executable rank modulo a prime, including singular matrices and matrices
needing row or column exchanges. A nonzero head pivot takes the fast path. -/
namespace P10_A264947.ModularRank

def matrix (p : ℕ) {n : ℕ} (A : Table n) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j => (A[i.val][j.val] : ZMod p)

private theorem cross_cast (p a b c d : ℕ) (hp : 0<p) :
    (cross p a b c d : ZMod p) = a*b-c*d := by
  have h : c*d%p ≤ a*b%p+p := by have := Nat.mod_lt (c*d) hp; omega
  simp only [cross,ZMod.natCast_mod,Nat.cast_sub h,Nat.cast_add,ZMod.natCast_self,Nat.cast_mul,add_zero]

theorem matrix_eliminate (p : ℕ) [hP : Fact p.Prime] {n : ℕ} (A : Table (n+1)) :
    matrix p (eliminate p A) = Exclusion.Pivot.reduced (matrix p A) := by
  ext i j
  simpa [matrix,eliminate,Exclusion.Pivot.reduced] using
    cross_cast p A[0][0] A[i.val+1][j.val+1] A[i.val+1][0] A[0][j.val+1] hP.out.pos

theorem matrix_exchange (p : ℕ) {n : ℕ} (A : Table (n+1)) (i j : Fin (n+1)) :
    matrix p (exchange A i j) = (matrix p A).submatrix (Equiv.swap 0 i) (Equiv.swap 0 j) := by
  ext a b
  simp [matrix,exchange]

private theorem matrix_zero (p : ℕ) {n : ℕ} (A : Table n) (h : pivot p A=none) :
    matrix p A=0 := by
  ext i j
  have hm : (i,j)∈positions n := by
    apply List.mem_flatMap.mpr
    exact ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩
  have hp := List.find?_eq_none.mp h (i,j) hm
  change (A[i.val][j.val] : ZMod p)=0
  rw [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  simpa using hp

/-- Correctness on all square matrices over a prime field, including every
possible partial-rank outcome. -/
theorem rank_eq (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Table n) :
    rank p n A=(matrix p A).rank := by
  induction n with
  | zero =>
    have h0 : matrix p A=0 := by ext i; exact i.elim0
    rw [rank,h0,Matrix.rank_zero]
  | succ n ih =>
    rw [rank]
    split_ifs with hn
    · have ok : matrix p A 0 0≠0 := by
        change (A[0][0] : ZMod p)≠0
        simpa only [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero] using hn
      rw [ih,matrix_eliminate,←Exclusion.Pivot.rank_reduced _ ok]
    · cases hp : pivot p A with
      | none => rw [matrix_zero p A hp,Matrix.rank_zero]
      | some ij =>
        rcases ij with ⟨i,j⟩
        have found : A[i.val][j.val]%p≠0 := by
          have hh := List.find?_some hp
          simpa using hh
        have ok : matrix p (exchange A i j) 0 0≠0 := by
          rw [matrix_exchange]
          simpa [matrix,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero] using found
        change rank p n (eliminate p (exchange A i j)) + 1=(matrix p A).rank
        rw [ih,matrix_eliminate,←Exclusion.Pivot.rank_reduced _ ok,matrix_exchange,Matrix.rank_submatrix]

end P10_A264947.ModularRank
