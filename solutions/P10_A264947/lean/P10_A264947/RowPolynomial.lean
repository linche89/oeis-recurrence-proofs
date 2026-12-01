import P10_A264947.Labelled
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.BigOperators.Fin

/-! The four-row coefficient formula used by the independent counting program. -/
namespace P10_A264947
open Finset

abbrev ColorContent := Fin 4 → ℕ
abbrev ContentPolynomial := AddMonoidAlgebra ℕ ColorContent

def RowProper {n : ℕ} (w : Fin n → Fin 4) : Prop :=
  ∀ i : Fin n, ∀ h : i.val+1 < n, w i ≠ w ⟨i.val+1,h⟩

instance {n : ℕ} (w : Fin n → Fin 4) : Decidable (RowProper w) := by
  unfold RowProper; infer_instance

def rowContent {n : ℕ} (w : Fin n → Fin 4) (v : Fin 4) : ℕ :=
  (univ.filter (fun j => w j = v)).card

/-- The coefficient at a content vector counts proper rows with that content. -/
noncomputable def rowPolynomial (n : ℕ) : ContentPolynomial :=
  ∑ w ∈ univ.filter (fun w : Fin n → Fin 4 => RowProper w), AddMonoidAlgebra.single (rowContent w) 1

private theorem cell_count {n : ℕ} (f : Arr n) (v : Fin 4) :
    (univ.filter fun rc : Fin 4 × Fin n => f rc.1 rc.2 = v).card = ∑ r, rowContent (f r) v := by
  classical
  simp only [rowContent, Finset.card_filter, Fintype.sum_prod_type]

private theorem balanced_iff {n : ℕ} (f : Arr n) :
    Balanced f ↔ (∑ r, rowContent (f r)) = fun _ => n := by
  unfold Balanced
  simp only [cell_count, funext_iff, Finset.sum_apply]

/-- Four independent ordered rows must have total content `(n,n,n,n)`. -/
theorem four_rows_coeff (n : ℕ) :
    ((rowPolynomial n)^4).coeff (fun _ => n) = labelledCount n := by
  classical
  rw [rowPolynomial, sum_pow', AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.prod_single, Finset.prod_const_one,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  unfold labelledCount
  congr 1
  ext f
  simp [Fintype.mem_piFinset, RowsProper, RowProper, balanced_iff]
  intro _
  exact ⟨fun h r => (mem_filter.mp (h r)).2, fun h r => mem_filter.mpr ⟨mem_univ _, h r⟩⟩

/-- Literal A264947, including its order-of-introduction condition, as a
diagonal coefficient of the fourth power of the proper-row polynomial. -/
theorem four_rows_eq_count (n : ℕ) (hn : 0 < n) :
    ((rowPolynomial n)^4).coeff (fun _ => n) = 24 * a n :=
  (four_rows_coeff n).trans (labelledCount_eq n hn)

private noncomputable def properTerm {n : ℕ} (w : Fin n → Fin 4) : ContentPolynomial :=
  if RowProper w then AddMonoidAlgebra.single (rowContent w) 1 else 0

/-- Content polynomial of proper rows of length `n+1` with given first color. -/
noncomputable def headPolynomial (n : ℕ) (v : Fin 4) : ContentPolynomial :=
  ∑ w : Fin n → Fin 4, properTerm (Fin.cons v w)

noncomputable def colorVariable (v : Fin 4) : ContentPolynomial :=
  AddMonoidAlgebra.single (fun j => if v = j then 1 else 0) 1

private theorem proper_cons {n : ℕ} (v : Fin 4) (w : Fin (n+1) → Fin 4) :
    RowProper (Fin.cons v w) ↔ v ≠ w 0 ∧ RowProper w := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    exact h i.succ (by dsimp; omega)
  · rintro ⟨h0, ht⟩
    intro i
    refine Fin.cases (fun _ => h0) (fun k hk => ?_) i
    exact ht k (by dsimp at hk; omega)

private theorem rowContent_cons {n : ℕ} (v : Fin 4) (w : Fin n → Fin 4) :
    rowContent (Fin.cons v w) = (fun j => if v = j then 1 else 0) + rowContent w := by
  funext j
  simp only [rowContent, Finset.card_filter, Fin.sum_univ_succ, Pi.add_apply,
    Fin.cons_zero, Fin.cons_succ]

private theorem prepend_term {n : ℕ} (v j : Fin 4) (w : Fin n → Fin 4) :
    properTerm (Fin.cons v (Fin.cons j w)) =
      if j ≠ v then colorVariable v * properTerm (Fin.cons j w) else 0 := by
  classical
  simp only [properTerm, proper_cons v, Fin.cons_zero, rowContent_cons v, colorVariable]
  by_cases hj : j = v <;> by_cases hw : RowProper (Fin.cons j w) <;>
    simp [hj, hw, Ne.symm, AddMonoidAlgebra.single_mul_single]

theorem sum_headPolynomial (n : ℕ) : rowPolynomial (n+1) = ∑ v, headPolynomial n v := by
  classical
  change (∑ w ∈ univ.filter (fun w : Fin (n+1) → Fin 4 => RowProper w),
    AddMonoidAlgebra.single (rowContent w) 1) = _
  rw [sum_filter]
  change (∑ w : Fin (n+1) → Fin 4, properTerm w) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 4)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem headPolynomial_zero (v : Fin 4) : headPolynomial 0 v = colorVariable v := by
  classical
  have hp (w : Fin 1 → Fin 4) : RowProper w := by intro i hi; omega
  have empty_content (w : Fin 0 → Fin 4) : rowContent w = 0 := by ext j; simp [rowContent]
  simp [headPolynomial, properTerm, hp, colorVariable, rowContent_cons, empty_content]

/-- The four-state transfer used to count proper rows. On the first step
the designated color is placed in front of any row whose head differs. -/
theorem headPolynomial_succ (n : ℕ) (v : Fin 4) : headPolynomial (n+1) v =
    colorVariable v * ∑ j ∈ univ.erase v, headPolynomial n j := by
  classical
  unfold headPolynomial
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 4)).sum_comp, Fintype.sum_prod_type]
  change (∑ j : Fin 4, ∑ w : Fin n → Fin 4, properTerm (Fin.cons v (Fin.cons j w))) = _
  simp_rw [prepend_term, ← Finset.ite_sum_zero, ← Finset.mul_sum]
  rw [← Finset.sum_filter, Finset.mul_sum]
  congr 1
  ext j
  simp

end P10_A264947
