import P09_A215562.Defs
import P08_A215570.Mobius
import P08_A215570.Residue

namespace P09
open Finset

/-- `[q^i](1-q)^{-m} = C(m+i-1, i)` (also correct for `m = 0` with truncated subtraction). -/
def negBin (m i : ℕ) : ℚ := ((m + i - 1).choose i : ℚ)

/-- `B_{n,l} = C(4n,l) [q^{l+1}] (1+q)^{4n+1} (1-q)^{-(4n-2-2l)}` (formula (9)). -/
def Bnl (n l : ℕ) : ℚ :=
  ((4 * n).choose l : ℚ) *
    ∑ i ∈ range (l + 2), (((4 * n + 1).choose i : ℚ) * negBin (4 * n - 2 - 2 * l) (l + 1 - i))


private lemma binomial_residue_diff (m k : ℕ) :
    PowerSeries.coeff k ((1+PowerSeries.X : PowerSeries ℚ)^m *
      ((2+PowerSeries.X : PowerSeries ℚ)⁻¹)^(k+2)) =
      (1/2:ℚ) * (gbin ((m:ℚ)/2) (k+1) - gbin (((m:ℚ)-1)/2) (k+1)) := by
  let X : PowerSeries ℚ := PowerSeries.X
  let f : PowerSeries ℚ := (1+X)^m * ((2+X)⁻¹)^(k+2)
  change PowerSeries.coeff k f = _
  rw [← PowerSeries.coeff_succ_X_mul k f]
  have e : X*f = (1+X)^(m+1) * ((2+X)⁻¹)^(k+2) - (1+X)^m * ((2+X)⁻¹)^(k+2) := by
    dsimp [f]; rw [pow_succ]; ring
  change PowerSeries.coeff (k+1) (X*f) = _
  rw [e, map_sub, P08.residue_at_one (m+1) (k+1), P08.residue_at_one m (k+1)]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  change (1/2:ℚ) * gbin ((m:ℚ)/2) (k+1) -
    (1/2:ℚ) * gbin (((m:ℚ)-1)/2) (k+1) = _
  ring

/-- The coefficient in formula (9) has the half-integral binomial form of Lemma 4.1
throughout the summation range. -/
theorem Bnl_eq_halfBinom {n l : ℕ} (hl : l < n) :
    Bnl n l = 2^(2*l+3) * ((4*n).choose l : ℚ) *
      (gbin (2*(n:ℚ)+1/2) (l+2) - gbin (2*(n:ℚ)) (l+2)) := by
  let p := 4*n-2-2*l
  have hp : 0 < p := by dsimp [p]; omega
  have h := P08.binomial_mobius (l+1) p (4*n+1) hp (by dsimp [p]; omega)
  unfold Bnl negBin
  rw [h, show 4*n+1-(p-1) = 2*l+4 by dsimp [p]; omega,
    show 4*n+1-(l+1+p-1) = l+3 by dsimp [p]; omega, binomial_residue_diff (4*n+1) (l+1)]
  push_cast
  rw [show (4*(n:ℚ)+1)/2 = 2*n+1/2 by ring,
    show (4*(n:ℚ)+1-1)/2 = 2*n by ring,
    show 2*l+4=(2*l+3)+1 by omega, pow_succ]
  ring

end P09
