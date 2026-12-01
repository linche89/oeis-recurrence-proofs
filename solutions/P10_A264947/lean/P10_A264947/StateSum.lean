import P10_A264947.StateRows
import P10_A264947.PolyDependence

namespace P10_A264947
open Polynomial Finset Matrix

/-- Shift rows of a finite sum of components. Each row may use its own nonzero
clearing polynomial. Linear dependence over the integer polynomial ring therefore
produces an identity valid also at specializations where a leading coefficient vanishes. -/
theorem component_sum_relation {m K : ℕ} (d : Fin m → ℕ) (hsize : (∑ i, d i)=K)
    (p : (i : Fin m) → Fin (d i+1) → ℤ[X]) (hp : ∀ i, p i (Fin.last (d i)) ≠ 0)
    (f : Fin m → ℕ → ℚ) (a : ℕ → ℚ)
    (hs : ∀ n, 1 ≤ n → a n = ∑ i, f i n)
    (hr : ∀ i n, 1 ≤ n → (∑ j : Fin (d i), evNat n (p i j.castSucc) * f i (n+j)) +
        evNat n (p i (Fin.last (d i))) * f i (n+d i) = 0) :
    ∃ q : Fin (K+1) → ℤ[X], q≠0 ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ i : Fin (K+1), evNat n (q i) * a (n+i) = 0 := by
  classical
  choose b row bnz hrow using fun (l : Fin (K+1)) (i : Fin m) =>
    cleared_component (p i) (f i) (hp i) (hr i) l
  let ix := Sigma (fun i : Fin m => Fin (d i))
  have hc : Fintype.card ix=K := by simp [ix, Fintype.card_sigma, hsize]
  let e : ix ≃ Fin K := Fintype.equivFinOfCardEq hc
  let D (l : Fin (K+1)) := ∏ i, b l i
  let remD (l : Fin (K+1)) (i : Fin m) := ∏ j ∈ univ.erase i, b l j
  have split (l : Fin (K+1)) (i : Fin m) : remD l i*b l i = D l := prod_erase_mul _ _ (mem_univ _)
  let hmat (l : Fin (K+1)) (c : Fin K) :=
    remD l (e.symm c).1 * row l (e.symm c).1 (e.symm c).2
  let u (n : ℕ) (c : Fin K) := f (e.symm c).1 (n+(e.symm c).2)
  have st (n : ℕ) (hn : 1 ≤ n) (l : Fin (K+1)) :
      (∑ c : Fin K, evNat n (hmat l c)*u n c) = evNat n (D l)*a (n+l) := by
    rw [← e.sum_comp, hs (n+l) (by omega), mul_sum]
    have coord (x : ix) : evNat n (hmat l (e x)) * u n (e x) =
        evNat n (remD l x.1 * row l x.1 x.2) * f x.1 (n+x.2) :=
      congrArg (fun y : ix => evNat n (remD l y.1 * row l y.1 y.2) * f y.1 (n+y.2))
        (e.symm_apply_apply x)
    simp_rw [coord]
    rw [Fintype.sum_sigma (fun x : Sigma (fun i : Fin m => Fin (d i)) => evNat n (remD l x.1 * row l x.1 x.2) * f x.1 (n+x.2))]
    refine sum_congr rfl fun i _ => ?_
    simp only [map_mul, mul_assoc, ← mul_sum]
    rw [hrow l i n hn, ← mul_assoc, ← map_mul, split]
  obtain ⟨v, vne, hv⟩ := polynomial_left_dependence hmat
  refine ⟨fun l => v l * D l, ?_, ?_⟩
  · intro hz
    apply vne
    funext l
    have h := congrFun hz l
    change v l * D l = 0 at h
    exact (mul_eq_zero.mp h).resolve_right (prod_ne_zero_iff.mpr fun i _ => bnz l i)
  · intro n hn
    calc (∑ l, evNat n (v l * D l) * a (n+l)) =
        ∑ l, evNat n (v l) * ∑ c : Fin K, evNat n (hmat l c)*u n c := by
          simp only [st n hn, map_mul, mul_assoc]
      _ = ∑ c : Fin K, evNat n (∑ l, v l*hmat l c)*u n c := by
        simp only [map_sum, map_mul, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
        ring
      _ = 0 := by simp [hv]

/-- A recurrence with nonzero top coefficient gives a cleared-state matrix by
taking the first K rows to be the scaled identity. -/
theorem state_of_top_relation {K : ℕ} (a : ℕ → ℚ) (q : Fin (K+1) → ℤ[X])
    (hnz : q (Fin.last K) ≠ 0)
    (hr : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin (K+1), evNat n (q i) * a (n+i) = 0) :
    ∃ (W : Matrix (Fin (K+1)) (Fin K) (ℤ[X])) (B : ℤ[X])
      (u : ℕ → Fin K → ℚ) (v : Fin (K+1) → ℤ[X]),
      B≠0 ∧ Wᵀ *ᵥ v=0 ∧ v (Fin.last K)≠0 ∧
      ∀ n : ℕ, 1≤n → ∀ l : Fin (K+1), (∑ j, evNat n (W l j)*u n j) = evNat n B*a (n+l) := by
  classical
  let b := q (Fin.last K)
  let W : Matrix (Fin (K+1)) (Fin K) (ℤ[X]) :=
    Fin.lastCases (fun j => -q j.castSucc) (fun i j => if i=j then b else 0)
  refine ⟨W,b,fun n j => a (n+j),q,hnz,?_,hnz,?_⟩
  · funext j
    change (∑ i, W i j * q i) = 0
    rw [Fin.sum_univ_castSucc]
    simp [W, b, mul_comm]
  · intro n hn l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · have h := hr n hn
      rw [Fin.sum_univ_castSucc] at h
      simp only [W, Fin.lastCases_last, map_neg, neg_mul, sum_neg_distrib]
      dsimp only [b]
      simp only [Fin.val_castSucc] at h
      linear_combination -h
    · rw [sum_eq_single i]
      · simp [W]
      · intro j _ hj; simp [W, Ne.symm hj]
      · simp

end P10_A264947
