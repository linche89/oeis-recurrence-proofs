/-
# The sequence A264947, defined from the OEIS definition

A264947(n) is the number of 4 × n arrays that contain n copies of each of 0, 1, 2, 3,
have no equal horizontal neighbours, and introduce new values 0..3 in row-major
sequential order.
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

namespace P10_A264947

/-- A `4 × n` array with entries in `{0,1,2,3}`. -/
abbrev Arr (n : ℕ) := Fin 4 → Fin n → Fin 4

/-- No two horizontally adjacent entries are equal. -/
def RowsProper {n : ℕ} (f : Arr n) : Prop :=
  ∀ r : Fin 4, ∀ c : Fin n, ∀ h : c.val + 1 < n, f r c ≠ f r ⟨c.val + 1, h⟩

/-- Every value `v ∈ {0,1,2,3}` occurs exactly `n` times. -/
def Balanced {n : ℕ} (f : Arr n) : Prop :=
  ∀ v : Fin 4, (Finset.univ.filter fun rc : Fin 4 × Fin n => f rc.1 rc.2 = v).card = n

/-- New values are introduced in the order 0, 1, 2, 3 when the array is read row by row:
an entry `v+1` is always preceded, in row-major order, by an entry `v`. -/
def Canonical {n : ℕ} (f : Arr n) : Prop :=
  ∀ r : Fin 4, ∀ c : Fin n, ∀ v : Fin 3, (f r c).val = v.val + 1 →
    ∃ r' : Fin 4, ∃ c' : Fin n, r'.val * n + c'.val < r.val * n + c.val ∧ (f r' c').val = v.val

instance {n : ℕ} (f : Arr n) : Decidable (RowsProper f) := by unfold RowsProper; infer_instance
instance {n : ℕ} (f : Arr n) : Decidable (Balanced f) := by unfold Balanced; infer_instance
instance {n : ℕ} (f : Arr n) : Decidable (Canonical f) := by unfold Canonical; infer_instance

/-- **A264947(n)**, literally from the definition. (`a 0 = 1`, from the empty array.) -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Arr n => RowsProper f ∧ Balanced f ∧ Canonical f).card

theorem a_one : a 1 = 1 := by native_decide
theorem a_two : a 2 = 60 := by native_decide

end P10_A264947
