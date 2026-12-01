import Mathlib

/-! Finite-length weighted walks on the nonnegative integers. The letters,
their integer steps and their weights in a commutative semiring are parameters. -/

namespace WeightedWalk

open Finset

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

def height (step : ι → ℤ) {L : ℕ} (w : Fin L → ι) (j : ℕ) : ℤ :=
  ∑ i ∈ univ.filter (fun i : Fin L => i.val < j), step (w i)

def valid (step : ι → ℤ) {L : ℕ} (w : Fin L → ι) (h : ℤ) : Prop :=
  (∀ j : Fin (L+1), 0 ≤ height step w j) ∧ height step w L = h

noncomputable def enumerate (step : ι → ℤ) (mark : ι → R) (L : ℕ) (h : ℤ) : R := by
  classical
  exact ∑ w ∈ univ.filter (fun w : Fin L → ι => valid step w h), ∏ i, mark (w i)

noncomputable def layer (step : ι → ℤ) (mark : ι → R) : ℕ → ℤ → R
  | 0, h => if h = 0 then 1 else 0
  | L+1, h => if h < 0 then 0 else ∑ v, layer step mark L (h-step v) * mark v

theorem layer_neg (step : ι → ℤ) (mark : ι → R) (L : ℕ) (h : ℤ) (hh : h < 0) :
    layer step mark L h = 0 := by
  cases L <;> simp [layer, hh, hh.ne]

omit [Fintype ι] in
private theorem height_snoc (step : ι → ℤ) {L : ℕ} (w : Fin L → ι) (v : ι) (j : ℕ) :
    height step (Fin.snoc w v) j = height step w j + if L < j then step v else 0 := by
  unfold height
  simp only [sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

omit [Fintype ι] in
private theorem valid_snoc (step : ι → ℤ) {L : ℕ} (w : Fin L → ι) (v : ι) (h : ℤ) (hh : 0 ≤ h) :
    valid step (Fin.snoc w v) h ↔ valid step w (h-step v) := by
  have last : height step (Fin.snoc w v) (L+1) = height step w L + step v := by
    rw [height_snoc, if_pos (by omega)]
    unfold height
    simp
  constructor
  · rintro ⟨hp, he⟩
    refine ⟨fun j => ?_, by rw [last] at he; omega⟩
    simpa [height_snoc, show ¬ L < j.val by omega] using hp j.castSucc
  · rintro ⟨hp, he⟩
    have eq := last.trans (by omega : height step w L + step v = h)
    refine ⟨fun j => ?_, eq⟩
    by_cases hj : j.val ≤ L
    · simpa [height_snoc, show ¬ L < j.val by omega] using hp ⟨j.val, by omega⟩
    · rw [show j.val = L+1 by omega, eq]
      exact hh

theorem enumerate_zero (step : ι → ℤ) (mark : ι → R) (h : ℤ) :
    enumerate step mark 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases e : h = 0 <;> simp [enumerate, valid, height, e, eq_comm]

theorem enumerate_neg (step : ι → ℤ) (mark : ι → R) (L : ℕ) (h : ℤ) (hh : h < 0) :
    enumerate step mark L h = 0 := by
  classical
  apply sum_eq_zero
  intro w hw
  obtain ⟨hp,he⟩ := (mem_filter.mp hw).2
  have e := hp (Fin.last L)
  change 0 ≤ height step w L at e
  omega

theorem enumerate_succ (step : ι → ℤ) (mark : ι → R) (L : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    enumerate step mark (L+1) h = ∑ v, enumerate step mark L (h-step v) * mark v := by
  classical
  unfold enumerate
  simp only [sum_filter, sum_mul]
  rw [← (Fin.snocEquiv (fun _ : Fin (L+1) => ι)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl (fun v _ => sum_congr rfl (fun w _ => ?_))
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, valid_snoc step w v h hh]
  split_ifs
  · rw [Fin.prod_univ_castSucc]
    simp
  · simp

theorem enumerate_eq_layer (step : ι → ℤ) (mark : ι → R) (L : ℕ) (h : ℤ) :
    enumerate step mark L h = layer step mark L h := by
  induction L generalizing h with
  | zero => exact enumerate_zero step mark h
  | succ L ih =>
    rcases lt_or_ge h 0 with hh | hh
    · rw [enumerate_neg _ _ _ _ hh, layer_neg _ _ _ _ hh]
    · simp only [layer, if_neg hh.not_gt, enumerate_succ step mark L h hh, ih]

/-- Regroup the word's marks by their multiplicities. -/
theorem prod_by_letter [DecidableEq ι] {L : ℕ} (w : Fin L → ι) (mark : ι → R) :
    (∏ i, mark (w i)) = ∏ v, mark v ^ (univ.filter (fun i => w i = v)).card := by
  rw [← prod_fiberwise univ w]
  refine prod_congr rfl (fun v _ => ?_)
  calc
    _ = ∏ _i ∈ univ.filter (fun i => w i = v), mark v :=
      prod_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
    _ = _ := by simp

theorem final_height [DecidableEq ι] {L : ℕ} (w : Fin L → ι) (step : ι → ℤ) :
    height step w L = ∑ v, ((univ.filter (fun i => w i = v)).card : ℤ) * step v := by
  simp [height]
  rw [← sum_fiberwise univ w]
  refine sum_congr rfl (fun v _ => ?_)
  calc
    _ = ∑ _i ∈ univ.filter (fun i => w i = v), step v :=
      sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
    _ = _ := by simp

end WeightedWalk
