import P09_A215562.Shifts
import P09_A215562.FiniteTelescoping

namespace P09.Telescope

open Finset PolyCert

private theorem extend_sum (α : ℚ) (m k : ℕ) (hm : m ≤ k) :
    ∑ l ∈ range m, U α m l = ∑ l ∈ range k, weight m l * supportedV α m l := by
  calc
    _ = ∑ l ∈ range m, weight m l * supportedV α m l := by
      refine sum_congr rfl fun l hl => ?_
      have hl' := mem_range.mp hl
      have hlq : (l : ℚ) + 1 ≤ m := by exact_mod_cast hl'
      have hp : 4*(m : ℚ) - 3 - 3*l ≠ 0 := by linarith [Nat.cast_nonneg (α := ℚ) l]
      rw [supportedV, if_pos hl']
      unfold weight
      field_simp
    _ = _ := by
      apply sum_subset (range_mono hm)
      intro l _ hl
      simp [supportedV, mem_range.mpr.mt hl]

private theorem component {α : ℚ} {r n : ℕ} {op : List P1} {A B D N X : P2} {s : ℕ → ℚ}
    (ha : 0 ≤ α) (hn : r + 2 ≤ n) (hlen : op.length ≤ r+1)
    (hid : ShiftIdentities α r op A B D N)
    (hg : ∀ x y : ℚ, A.eval x y * X.eval x (y+1) - B.eval x y * X.eval x y = N.eval x y)
    (hD : ∀ x y : ℚ, 0 ≤ x → y < 2*x - 1 → D.eval x y ≠ 0)
    (hB : B.eval n 0 = 0) (hs : ∀ m, m ≠ 0 → s m = ∑ l ∈ range m, U α m l) :
    opApply op s n = 0 := by
  apply finite_telescoping (V := supportedV α) ha hn hlen hid hg _ hB
  · simp [supportedV]
  · intro j hj
    rw [hs _ (by omega), extend_sum α (n+j) (n+r) (by omega)]
  · intro i _ l _
    rw [downDen_eval, downNum_eval, mul_comm _ (supportedV _ _ _),
      mul_comm _ (supportedV _ _ _)]
    exact supportedV_vshift α (n+i) l
  · intro l _
    rw [rightDen_eval, rightNum_eval, mul_comm _ (supportedV _ _ _),
      mul_comm _ (supportedV _ _ _)]
    exact supportedV_hshift α (n+r) l
  · intro l hl
    apply hD _ _ (Nat.cast_nonneg _)
    exact_mod_cast (show (l:ℤ) < 2 * (n:ℤ) - 1 by omega)

theorem zero_component (n : ℕ) (hn : 5 ≤ n)
    (hg : ∀ x y : ℚ, Zero.A.eval x y * Zero.X.eval x (y+1) -
      Zero.B.eval x y * Zero.X.eval x y = Zero.N.eval x y) : opApply Ore.Pz s0 n = 0 :=
  component (r := 3) (by norm_num) hn (by decide) zeroIdentities hg zero_regular
    (zero_B_at_zero _) (fun m hm => by simp [s0, hm])

theorem half_component (n : ℕ) (hn : 6 ≤ n)
    (hg : ∀ x y : ℚ, Half.A.eval x y * Half.X.eval x (y+1) -
      Half.B.eval x y * Half.X.eval x y = Half.N.eval x y) : opApply Ore.Qh sh n = 0 :=
  component (r := 4) (by norm_num) hn (by decide) halfIdentities hg half_regular
    (half_B_at_zero _) (fun m hm => by simp [sh, hm])

end P09.Telescope
