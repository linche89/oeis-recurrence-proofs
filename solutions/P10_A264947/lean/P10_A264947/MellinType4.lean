import Mathlib.Data.List.GetD
import P10_A264947.Mellin
import P10_A264947.OreReduction
import P10_A264947.Checks

namespace P10_A264947.Mellin
open Finset Checks Data Actual41

/-- Normalized Euler operator Q with rows indexed by the power of theta. -/
def type4Q : List (List ℤ) := parseRows ore4QStr

private def computed (j : ℕ) : List ℤ := (List.range type4Q.length).foldl
  (fun acc k => padd acc (pscale ((type4Q.getD k []).getD (5-j) 0) (ppow [(j:ℤ),1] k))) []

private def computedTable := (List.range 6).map computed
private def scale4 : ℤ := listGcd computedTable.flatten

private lemma eval_add (a b : List ℤ) (x : ℤ) :
    evalRow (padd a b) x = evalRow a x + evalRow b x := by
  induction a generalizing b with
  | nil => simp [padd, evalRow]
  | cons a l ih =>
    cases b with
    | nil => simp [padd, evalRow]
    | cons b m =>
      change (a+b)+x*evalRow (padd l m) x = (a+x*evalRow l x)+(b+x*evalRow m x)
      rw [ih]; ring

private lemma eval_scale (c x : ℤ) (a : List ℤ) : evalRow (pscale c a) x = c*evalRow a x := by
  induction a with
  | nil => simp [evalRow, pscale]
  | cons a l ih =>
    change c*a+x*evalRow (pscale c l) x = c*(a+x*evalRow l x)
    rw [ih]; ring

theorem eval_mul (a b : List ℤ) (x : ℤ) : evalRow (pmul a b) x = evalRow a x * evalRow b x := by
  induction a with
  | nil => simp [pmul, evalRow]
  | cons a l ih =>
    rw [pmul, eval_add, eval_scale]
    change a*evalRow b x+(0+x*evalRow (pmul l b) x) = (a+x*evalRow l x)*evalRow b x
    rw [ih]; ring

theorem eval_power (a : List ℤ) (x : ℤ) (k : ℕ) : evalRow (ppow a k) x = (evalRow a x)^k := by
  induction k with
  | zero => simp [ppow, evalRow]
  | succ k ih => rw [ppow, eval_mul, ih, pow_succ]

private lemma eval_zero {a : List ℤ} (h : pIsZero a=true) (x : ℤ) : evalRow a x = 0 := by
  induction a with
  | nil => simp [evalRow]
  | cons a l ih =>
    have hh : a=0 ∧ pIsZero l=true := by simpa [pIsZero] using h
    change a+x*evalRow l x = 0
    rw [hh.1, ih hh.2]; ring

private lemma eval_fold (f : ℕ → List ℤ) (l : List ℕ) (x : ℤ) (a : List ℤ) :
    evalRow (l.foldl (fun acc k => padd acc (f k)) a) x =
      evalRow a x + (l.map fun k => evalRow (f k) x).sum := by
  induction l generalizing a with
  | nil => simp
  | cons k l ih => simp [ih, eval_add, add_assoc]

private lemma sum_fin (f : ℕ → ℤ) (d : ℕ) :
    ((List.range d).map f).sum = ∑ i : Fin d, f i := by
  induction d with
  | zero => simp
  | succ n ih => simp [List.range_succ, Fin.sum_univ_castSucc, ih]

private lemma eval_computed (j : Fin 6) (n : ℕ) : evalRow (computed j) n =
    ∑ k : Fin type4Q.length, (type4Q.getD k []).getD (5-j.val) 0 * ((n:ℤ)+j.val)^k.val := by
  rw [computed, eval_fold, sum_fin]
  simp only [eval_scale, eval_power]
  change 0 + _ = _
  simp [evalRow, add_comm]

private lemma scale_ne (check : mellin4_check = true) : scale4 ≠ 0 := by
  have h : (scale4 != 0)=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).1
  simpa using h

private lemma coefficients (check : mellin4_check = true) (j : Fin 6) (n : ℕ) :
    scale4 * evalRow (rec4.getD j []) n =
      ∑ k : Fin type4Q.length, (type4Q.getD k []).getD (5-j.val) 0 * ((n:ℤ)+j.val)^k.val := by
  have h := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2) j.val (List.mem_range.mpr j.isLt)
  have hz : pIsZero (psub (computedTable.getD j []) (pscale scale4 (rec4.getD j []))) = true :=
    (Bool.and_eq_true_iff.mp h).1
  have get : computedTable.getD j [] = computed j := by
    rw [List.getD_eq_getElem _ _ (by simp [computedTable])]
    simp [computedTable]
  rw [get] at hz
  have hh := eval_zero hz n
  rw [psub, eval_add, eval_scale, eval_scale, eval_computed] at hh
  linarith

/-- Collect the coefficients of a single forward shift before evaluation at n. -/
def weightedRow (o : ℕ) (c : ℕ → ℤ) (basis : ℕ → List ℤ) : List ℤ :=
  (List.range o).foldl (fun acc k => padd acc (pscale (c k) (basis k))) []

theorem checked_weightedRow (o : ℕ) (c : ℕ → ℤ) (basis : ℕ → List ℤ) (row : List ℤ)
    (h : pIsZero (psub (weightedRow o c basis) row)=true) (n : ℤ) :
    evalRow row n = ∑ k : Fin o, c k * evalRow (basis k) n := by
  have e := eval_zero h n
  rw [psub, eval_add, eval_scale, weightedRow, eval_fold, sum_fin] at e
  simp only [eval_scale] at e
  change 0 + _ + -1 * evalRow row n = 0 at e
  linarith

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]

/-- The compressed type-4 operator applied to the amplitude is a transverse divergence. -/
def type4_exact (P : ClosedPeriod K A) (φ : A) : Prop :=
  ∃ x y : A, (∑ j : Fin 6, ∑ k : Fin type4Q.length, (((type4Q.getD k []).getD (5-j.val) 0 : ℤ):A) *
    (((P.t^((5-j.val:ℕ):ℤ):Aˣ):A) * P.theta^[k.val] φ)) = P.dx x + P.dy y

/-- The true order-five recurrence, including its primitive normalization, holds for every
moment of an amplitude satisfying the supplied exact Euler-operator identity. -/
theorem type4_recurrence (check : mellin4_check = true) (P : ClosedPeriod K A) (φ : A)
    (he : type4_exact P φ) (n : ℕ) :
    ∑ j : Fin 6, (evalRow (rec4.getD j []) n : K) * moment P (n+j.val) φ = 0 := by
  obtain ⟨x,y,cert⟩ := he
  have h := theta_recurrence P (d:=5)
    (fun (j:Fin 6) (k:Fin type4Q.length) => (type4Q.getD k []).getD (5-j.val) 0) φ x y cert n
  have row (j : Fin 6) : (scale4:K) * (evalRow (rec4.getD j []) n : K) =
      ∑ k : Fin type4Q.length, (((type4Q.getD k []).getD (5-j.val) 0 : ℤ):K) *
        ((n:K)+j.val)^k.val := by exact_mod_cast coefficients check j n
  apply (mul_eq_zero.mp (show (scale4:K) * _ = 0 from ?_)).resolve_left (by exact_mod_cast scale_ne check)
  rw [mul_sum]
  simpa only [← mul_assoc, row] using h

end P10_A264947.Mellin
