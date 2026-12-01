import P10_A264947.Kronecker

/-! Fraction-free elimination of the leading Euler coefficient, with a
single-point image that is executable without constructing large polynomials. -/
namespace P10_A264947.OrePseudo
open Checks P10_A264947.Kronecker EulerAction Finset Mellin

def row {α : Type*} (n : ℕ) (f : ℕ → α) := List.ofFn (fun k : Fin n => f k.val)

theorem lookup {α : Type*} (n : ℕ) (f : ℕ → α) (k : ℕ) (defaultValue : α) :
    (row n f).getD k defaultValue = if k<n then f k else defaultValue := by
  by_cases h : k<n
  · simp [row,List.getD,h]
  · rw [List.getD_eq_default,if_neg h]
    simpa [row] using Nat.le_of_not_gt h

def step {α : Type*} (zero : α) (mulSub : α → α → α → α → α) (r j : ℕ)
    (lc : α) (F : ℕ → ℕ → α) (R : List α) : List α :=
  row (r+j) fun k => mulSub lc (R.getD k zero) (R.getD (r+j) zero) (F j k)

def finish {α : Type*} (zero : α) (mulSub : α → α → α → α → α) (r : ℕ)
    (lc : α) (F : ℕ → ℕ → α) : ℕ → List α → List α
  | 0, R => R
  | j+1, R => finish zero mulSub r lc F j (step zero mulSub r j lc F R)

def nilImage : Image := ⟨0,0⟩

def rowMatches (bits : ℕ) (p : List (List ℤ)) (s : List Image) : Prop :=
  ∀ k, Matches bits (p.getD k []) (s.getD k nilImage)

theorem images_match (bits : ℕ) (p : List (List ℤ)) : rowMatches bits p (p.map (image bits)) := by
  intro i
  by_cases hi : i<p.length
  · simp [List.getD,hi,matches_image]
  · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)]
    exact ⟨rfl,le_rfl⟩

theorem finish_matches (bits r n : ℕ) (lc : List ℤ) (F : ℕ → ℕ → List ℤ)
    (p : List (List ℤ)) (s : List Image) (hs : rowMatches bits p s) :
    rowMatches bits (finish [] subProducts r lc F n p)
      (finish nilImage subImages r (image bits lc) (fun j k => image bits (F j k)) n s) := by
  induction n generalizing p s with
  | zero => exact hs
  | succ j ih =>
    apply ih
    intro k
    simp only [step,lookup]
    by_cases h : k<r+j
    · simp only [if_pos h]
      exact matches_sub (matches_image _ _) (hs k) (hs (r+j)) (matches_image _ _)
    · simp only [if_neg h]
      exact ⟨rfl,le_rfl⟩

section Action
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

def applyRow (P : ClosedPeriod K A) (φ : A) (m : ℕ) (R : List (List ℤ)) :=
  ∑ k ∈ range m, val (P.t:A) (R.getD k []) * P.theta^[k] φ

/-- The Ore cancellation step as an equality of actions in an arbitrary closed period. -/
theorem stage_value (P : ClosedPeriod K A) (φ : A) (r j : ℕ) (lc : List ℤ)
    (F : ℕ → ℕ → List ℤ) (R : List (List ℤ)) (hlead : F j (r+j)=lc) :
    applyRow P φ (r+j) (step [] subProducts r j lc F R) =
      val (P.t:A) lc * applyRow P φ (r+j+1) R -
      val (P.t:A) (R.getD (r+j) []) * (∑ k ∈ range (r+j+1), val (P.t:A) (F j k)*P.theta^[k] φ) := by
  unfold applyRow
  rw [sum_range_succ,sum_range_succ,hlead]
  simp only [mul_add,mul_sum]
  calc
    _ = ∑ k ∈ range (r+j), (val (P.t:A) lc*(val (P.t:A) (R.getD k [])*P.theta^[k] φ) -
        val (P.t:A) (R.getD (r+j) [])*(val (P.t:A) (F j k)*P.theta^[k] φ)) := by
      apply sum_congr rfl
      intro k hk
      rw [step,lookup,if_pos (mem_range.mp hk),subProducts,psub,val_add,val_scale,val_mul,val_mul]
      push_cast
      ring
    _ = _ := by rw [sum_sub_distrib]; ring

/-- Exactness lifts from the final remainder to the starting operator. Only
the original leading coefficient is inverted during this backward induction. -/
theorem exact_of_remainder (P : ClosedPeriod K A) (φ : A) (r n : ℕ) (lc : List ℤ)
    (F : ℕ → ℕ → List ℤ) (R : List (List ℤ)) (hlc : IsUnit (val (P.t:A) lc))
    (hlead : ∀ j<n, F j (r+j)=lc)
    (hframes : ∀ j<n, Exact P (∑ k ∈ range (r+j+1), val (P.t:A) (F j k)*P.theta^[k] φ))
    (he : Exact P (applyRow P φ r (finish [] subProducts r lc F n R))) :
    Exact P (applyRow P φ (r+n) R) := by
  induction n generalizing R with
  | zero => exact he
  | succ j ih =>
    let M := step [] subProducts r j lc F R
    have hm : Exact P (applyRow P φ (r+j) M) :=
      ih M (fun i hi => hlead i (by omega)) (fun i hi => hframes i (by omega)) he
    have hs := exact_scale P (hframes j (by omega)) (val (P.t:A) (R.getD (r+j) []))
      (val_constant P.dx _ P.dx_t _) (val_constant P.dy _ P.dy_t _)
    obtain ⟨a,b,hab⟩ := hm
    obtain ⟨c,d,hcd⟩ := hs
    apply exact_cancel P _ _ hlc (val_constant P.dx _ P.dx_t _) (val_constant P.dy _ P.dy_t _)
    refine ⟨a+c,b+d,?_⟩
    have h := stage_value P φ r j lc F R (hlead j (by omega))
    change applyRow P φ (r+j) M=_ at h
    rw [hab,hcd] at h
    rw [map_add,map_add]
    linear_combination -h
end Action
end P10_A264947.OrePseudo
