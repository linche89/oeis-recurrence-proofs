import P10_A264947.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Equiv.Fin.Basic

/-! Removing the label-order convention by sorting the four colors by their
first positions in row-major order. Every nonempty balanced array uses every color. -/
namespace P10_A264947
open Finset

def labelledCount (n : ℕ) : ℕ :=
  (univ.filter fun f : Arr n => RowsProper f ∧ Balanced f).card

private def positions {n : ℕ} (f : Arr n) (v : Fin 4) : Set ℕ :=
  {k | ∃ (r : Fin 4) (c : Fin n), r.val*n+c.val = k ∧ f r c = v}

private noncomputable def firstPos {n : ℕ} (f : Arr n) (v : Fin 4) : ℕ := sInf (positions f v)

private theorem first_mem {n : ℕ} (hn : 0 < n) {f : Arr n} (hb : Balanced f) (v : Fin 4) :
    firstPos f v ∈ positions f v := by
  apply Nat.sInf_mem
  have hp := Finset.card_pos.mp ((hb v).symm ▸ hn)
  obtain ⟨⟨r,c⟩, h⟩ := hp
  exact ⟨_, r, c, rfl, (mem_filter.mp h).2⟩

private theorem first_le {n : ℕ} (f : Arr n) (r : Fin 4) (c : Fin n) :
    firstPos f (f r c) ≤ r.val*n+c.val :=
  Nat.sInf_le ⟨r,c,rfl,rfl⟩

private theorem first_inj {n : ℕ} (hn : 0 < n) {f : Arr n} (hb : Balanced f) :
    Function.Injective (firstPos f) := by
  intro v w hvw
  obtain ⟨r,c,he,hv⟩ := first_mem hn hb v
  obtain ⟨r',c',he',hw⟩ := first_mem hn hb w
  have hpos : r.val*n+c.val = r'.val*n+c'.val := he.trans (hvw.trans he'.symm)
  have hc : (r,c) = (r',c') := by
    apply finProdFinEquiv.injective
    apply Fin.ext
    change c.val+n*r.val = c'.val+n*r'.val
    simpa only [Nat.add_comm, Nat.mul_comm] using hpos
  cases hc
  exact hv.symm.trans hw

private theorem canonical_iff {n : ℕ} (hn : 0 < n) {f : Arr n} (hb : Balanced f) :
    Canonical f ↔ StrictMono (firstPos f) := by
  constructor
  · intro h
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    obtain ⟨r,c,he,hv⟩ := first_mem hn hb j.succ
    obtain ⟨r',c',hl,hv'⟩ := h r c j (by rw [hv]; rfl)
    have hg : f r' c' = j.castSucc := Fin.ext hv'
    have hh := first_le f r' c'
    rw [hg] at hh
    exact hh.trans_lt (he ▸ hl)
  · intro h r c j hv
    have hg : f r c = j.succ := Fin.ext hv
    have hl := h (Fin.castSucc_lt_succ (i := j))
    have hh := first_le f r c
    rw [hg] at hh
    obtain ⟨r',c',he,hv'⟩ := first_mem hn hb j.castSucc
    exact ⟨r', c', he.trans_lt (hl.trans_le hh), congrArg Fin.val hv'⟩

private def relabel {n : ℕ} (σ : Equiv.Perm (Fin 4)) (f : Arr n) : Arr n :=
  fun r c => σ (f r c)

private theorem relabel_valid {n : ℕ} {f : Arr n} (hr : RowsProper f) (hb : Balanced f)
    (σ : Equiv.Perm (Fin 4)) : RowsProper (relabel σ f) ∧ Balanced (relabel σ f) := by
  refine ⟨fun r c h => σ.injective.ne (hr r c h), fun v => ?_⟩
  simpa only [relabel, ← σ.eq_symm_apply] using hb (σ.symm v)

private theorem first_relabel {n : ℕ} (σ : Equiv.Perm (Fin 4)) (f : Arr n) (v : Fin 4) :
    firstPos (relabel σ f) v = firstPos f (σ.symm v) := by
  simp only [firstPos, positions, relabel, ← σ.eq_symm_apply]

private noncomputable def colorOrder {n : ℕ} (f : Arr n) := Tuple.sort (firstPos f)

private theorem normalized_canonical {n : ℕ} (hn : 0 < n) {f : Arr n}
    (hr : RowsProper f) (hb : Balanced f) : Canonical (relabel (colorOrder f).symm f) := by
  apply (canonical_iff hn (relabel_valid hr hb _).2).mpr
  have h := (Tuple.monotone_sort (firstPos f)).strictMono_of_injective
    ((first_inj hn hb).comp (colorOrder f).injective)
  intro i j hij
  simpa only [Function.comp_apply, first_relabel, Equiv.symm_symm, colorOrder] using h hij

private theorem order_of_canonical {n : ℕ} (hn : 0 < n) {f : Arr n} (hb : Balanced f)
    (hc : Canonical f) (σ : Equiv.Perm (Fin 4)) : colorOrder (relabel σ f) = σ := by
  apply Eq.symm
  have hm : StrictMono (firstPos (relabel σ f) ∘ σ) := by
    simpa only [Function.comp_def, first_relabel, Equiv.symm_apply_apply] using
      (canonical_iff hn hb).mp hc
  exact Tuple.eq_sort_iff.mpr ⟨hm.monotone, fun _ _ hij he => False.elim ((hm hij).ne he)⟩

private abbrev Labelled (n : ℕ) := ↥(univ.filter fun f : Arr n => RowsProper f ∧ Balanced f)
private abbrev Unlabelled (n : ℕ) :=
  ↥(univ.filter fun f : Arr n => RowsProper f ∧ Balanced f ∧ Canonical f)

private noncomputable def labellingEquiv (n : ℕ) (hn : 0 < n) :
    Unlabelled n × Equiv.Perm (Fin 4) ≃ Labelled n where
  toFun z := ⟨relabel z.2 z.1.val, mem_filter.mpr ⟨mem_univ _,
    relabel_valid (mem_filter.mp z.1.property).2.1 (mem_filter.mp z.1.property).2.2.1 _⟩⟩
  invFun z :=
    let hr := (mem_filter.mp z.property).2.1
    let hb := (mem_filter.mp z.property).2.2
    let σ := colorOrder z.val
    let hnrm := relabel_valid hr hb σ.symm
    (⟨relabel σ.symm z.val, mem_filter.mpr ⟨mem_univ _, hnrm.1, hnrm.2,
      normalized_canonical hn hr hb⟩⟩, σ)
  left_inv z := by
    obtain ⟨f, σ⟩ := z
    have hh := (mem_filter.mp f.property).2
    have ho := order_of_canonical hn hh.2.1 hh.2.2 σ
    apply Prod.ext
    · apply Subtype.ext
      change relabel (colorOrder (relabel σ f.val)).symm (relabel σ f.val) = f.val
      rw [ho]
      funext r c
      exact σ.symm_apply_apply _
    · exact ho
  right_inv z := by
    apply Subtype.ext
    funext r c
    exact (colorOrder z.val).apply_symm_apply _

/-- For every positive width, forgetting the canonical-order condition gives
exactly 24 labelled proper balanced arrays per A264947 array. -/
theorem labelledCount_eq (n : ℕ) (hn : 0 < n) : labelledCount n = 24 * a n := by
  have h := Fintype.card_congr (labellingEquiv n hn)
  simp only [Fintype.card_prod, Labelled, Unlabelled, Fintype.card_coe, Fintype.card_perm,
    Fintype.card_fin] at h
  unfold labelledCount a
  simpa only [show Nat.factorial 4 = 24 by decide, Nat.mul_comm 24] using h.symm

end P10_A264947
