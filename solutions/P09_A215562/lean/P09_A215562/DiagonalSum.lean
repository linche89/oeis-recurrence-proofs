import P09_A215562.Row
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Cast

namespace P09.WalkKernel

open Finset

/-- Reindex the support of the diagonal by the two independent nonnegative
multiplicities. The equality constrains the total order N=K+1. -/
theorem reindex_positive {R : Type*} [AddCommMonoid R] (n : ℕ) (hn : 0<n)
    (f : ℕ → ℕ → ℕ → R) :
    (∑ K ∈ range (4*n), ∑ j ∈ range (K+2), ∑ k ∈ range (j+1),
      if 2*(k/2)=k ∧ (K+1-j)+2*(j-k)+3*(k/2)=n then f K j k else 0) =
    ∑ s ∈ range (n/3+1), ∑ t ∈ range (n/2+1),
      if 3*s+2*t≤n then f (n-s-t-1) (2*s+t) (2*s) else 0 := by
  let src : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    ((range (4*n)).sigma fun K => (range (K+2)).sigma fun j => range (j+1)).filter
      fun z => 2*(z.2.2/2)=z.2.2 ∧ (z.1+1-z.2.1)+2*(z.2.1-z.2.2)+3*(z.2.2/2)=n
  let dst : Finset (Σ _ : ℕ, ℕ) :=
    ((range (n/3+1)).sigma fun _ => range (n/2+1)).filter fun z => 3*z.1+2*z.2 ≤ n
  have src_mem (K j k : ℕ) : (⟨K,⟨j,k⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ src ↔
      K<4*n ∧ j≤K+1 ∧ k≤j ∧ 2*(k/2)=k ∧ (K+1-j)+2*(j-k)+3*(k/2)=n := by
    simp only [src,mem_filter,mem_sigma,mem_range]
    omega
  have dst_mem (s t : ℕ) : (⟨s,t⟩ : Σ _ : ℕ, ℕ) ∈ dst ↔ 3*s+2*t≤n := by
    simp only [dst,mem_filter,mem_sigma,mem_range]
    omega
  calc
    _ = ∑ z ∈ src, f z.1 z.2.1 z.2.2 := by
      simp only [src, sum_filter, sum_sigma]
    _ = ∑ z ∈ dst, f (n-z.1-z.2-1) (2*z.1+z.2) (2*z.1) := by
      refine sum_bij' (fun z _ => ⟨z.2.2/2,z.2.1-z.2.2⟩)
        (fun z _ => ⟨n-z.1-z.2-1, ⟨2*z.1+z.2,2*z.1⟩⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨K,j,k⟩ h
        obtain ⟨_,_,_,_,_⟩ := (src_mem K j k).mp h
        apply (dst_mem _ _).mpr; dsimp; omega
      · rintro ⟨s,t⟩ h
        have he := (dst_mem s t).mp h
        apply (src_mem _ _ _).mpr
        dsimp; omega
      · rintro ⟨K,j,k⟩ h
        obtain ⟨_,_,_,_,_⟩ := (src_mem K j k).mp h
        change (⟨n-k/2-(j-k)-1,⟨2*(k/2)+(j-k),2*(k/2)⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) = ⟨K,⟨j,k⟩⟩
        rw [show n-k/2-(j-k)-1=K by omega, show 2*(k/2)+(j-k)=j by omega, show 2*(k/2)=k by omega]
      · rintro ⟨s,t⟩ _
        change (⟨2*s/2,2*s+t-2*s⟩ : Σ _ : ℕ, ℕ) = ⟨s,t⟩
        rw [show 2*s/2=s by omega, show 2*s+t-2*s=t by omega]
      · rintro ⟨K,j,k⟩ h
        obtain ⟨_,_,_,_,_⟩ := (src_mem K j k).mp h
        change f K j k = f (n-k/2-(j-k)-1) (2*(k/2)+(j-k)) (2*(k/2))
        congr 1 <;> omega
    _ = _ := by simp only [dst,sum_filter,sum_sigma]

/-- The three successive binomial choices give the factorial factor in
formula (8), including the division by the inner Lagrange order. -/
theorem diagonal_factor (n s t : ℕ) (hn : 0<n) (hs : 3*s+2*t≤n) :
    (1/((n-s-t : ℕ):ℚ)) * ((n-s-t).choose (2*s+t) : ℚ) *
      ((2*s+t).choose (2*s) : ℚ) * ((2*s).choose s : ℚ) = rFactor n s t := by
  let N := n-s-t
  have hp : 0<N := by dsimp [N]; omega
  have hN : (N.factorial : ℚ) = (N:ℚ)*((N-1).factorial:ℚ) := by
    have e := Nat.factorial_succ (N-1)
    rw [show N-1+1=N by omega] at e
    exact_mod_cast e
  change (1/(N:ℚ))*(N.choose (2*s+t):ℚ)*_ * _ = _
  rw [Nat.cast_choose ℚ (show 2*s+t≤N by dsimp [N];omega),
      Nat.cast_choose ℚ (show 2*s≤2*s+t by omega), Nat.cast_choose ℚ (show s≤2*s by omega),
      hN, show N-(2*s+t)=n-3*s-2*t by dsimp [N]; omega,
      show 2*s+t-2*s=t by omega, show 2*s-s=s by omega]
  unfold rFactor
  change _ = ((N-1).factorial : ℚ) / _
  have hq : (N : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

end P09.WalkKernel
