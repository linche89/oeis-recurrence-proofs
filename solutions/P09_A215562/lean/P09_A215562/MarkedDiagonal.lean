import P09_A215562.ImplicitSeries
import P09_A215562.Positive
import P08_A215570.MarkedDiagonal

namespace P09.WalkKernel

open Finset PowerSeries
open P08.MarkedDiagonal (block block_mul block_pow exp4)
private abbrev Series := PowerSeries WalkWeights
private abbrev QSeries := PowerSeries ℚ

noncomputable abbrev axis : QSeries →ₐ[ℚ] Series := P08.MarkedDiagonal.axis
noncomputable abbrev delta := P08.MarkedDiagonal.diagonal

theorem delta_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Series) :
    delta n (∑ j ∈ s, f j) = ∑ j ∈ s, delta n (f j) := P08.MarkedDiagonal.diag_sum _ _ _

theorem delta_mul_nat (n c : ℕ) (f : Series) : delta n (f*(c:Series)) = delta n f*c :=
  P08.MarkedDiagonal.diag_mul_nat _ _ _

theorem delta_mul_rat (n : ℕ) (c : ℚ) (f : Series) :
    delta n (f*algebraMap ℚ Series c) = delta n f*c := by
  rw [mul_comm f, ← Algebra.smul_def]
  change MvPolynomial.coeff _ (coeff (4*n) (c • f)) = _
  rw [PowerSeries.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
  rfl

private lemma z0 : markedStep 0 = block 1 0 0 0 := by simp [markedStep,block,exp4,MvPolynomial.X,mul_comm]
private lemma z1 : markedStep 1 = block 0 1 0 0 := by simp [markedStep,block,exp4,MvPolynomial.X,mul_comm]
private lemma z2 : markedStep 2 = block 0 0 1 0 := by simp [markedStep,block,exp4,MvPolynomial.X,mul_comm]
private lemma z3 : markedStep 3 = block 0 0 0 1 := by simp [markedStep,block,exp4,MvPolynomial.X,mul_comm]

private lemma x_block : xMark = block 0 1 1 0 := by rw [xMark,z1,z2,block_mul]
private lemma q_block : qMark = block 1 0 0 1 := by rw [qMark,z0,z3,block_mul]
private lemma h_block : hMark = block 0 3 0 1 + block 1 0 3 0 := by
  rw [hMark,z0,z1,z2,z3,block_pow,block_pow,block_mul,block_mul]

theorem axis_X : axis X = qMark := P08.MarkedDiagonal.axis_X.trans q_block.symm
theorem axis_inv : axis ((1-X)⁻¹) = invOfUnit (1-qMark) 1 := by
  rw [q_block]; exact P08.MarkedDiagonal.axis_inv

private lemma expand_h (i k p : ℕ) (g : QSeries) :
    xMark^i*hMark^k*qMark^p*axis g =
      ∑ j ∈ range (k+1), (block (k-j+p) (i+3*j) (i+3*(k-j)) (j+p)*axis g)*(k.choose j : Series) := by
  rw [x_block, h_block, q_block, add_pow]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl (fun j _ => ?_)
  calc
    _ = ((block 0 1 1 0 ^ i * ((block 0 3 0 1)^j * (block 1 0 3 0)^(k-j))) *
        (block 1 0 0 1)^p * axis g) * (k.choose j : Series) := by ring
    _ = _ := by
      simp only [block_pow,block_mul,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,
        Nat.mul_comm j 3, Nat.mul_comm (k-j) 3]

/-- The two monomials of h must occur equally often. The length coefficient
then leaves a single ordinary coefficient on the bd axis. -/
theorem delta_sparse (n i k p : ℕ) (g : QSeries) :
    delta n (xMark^i*hMark^k*qMark^p*axis g) =
      if 2*(k/2)=k ∧ i+3*(k/2)=n ∧ k/2+p≤n then
        (k.choose (k/2):ℚ)*coeff (n-k/2-p) g else 0 := by
  rw [expand_h, delta_sum]
  simp only [delta_mul_nat, P08.MarkedDiagonal.block_axis_diag]
  rw [sum_eq_single (k/2)]
  · by_cases h : 2*(k/2)=k ∧ i+3*(k/2)=n ∧ k/2+p≤n
    · rw [if_pos h, if_pos (by omega), show n-(k-k/2+p) = n-k/2-p by omega, mul_comm]
    · rw [if_neg h, if_neg (by omega), zero_mul]
  · intro j hj hne
    rw [mem_range] at hj
    rw [if_neg (by omega),zero_mul]
  · intro hn
    exact False.elim (hn (mem_range.mpr (by omega)))

/-- After the three nonnegative exponents select a diagonal, the remaining
q coefficient is the binomial kernel B of the positive formula. -/
theorem radial_Bnl (n l r t k : ℕ) (hl : l<n) (hw : 4*r+8*t+6*k=4*n) :
    ((4*n).choose l : ℚ) * coeff (l+1) ((1+X : QSeries)^(4*n+1) * (1-X)^(2*(l+1)) *
      ((1-X : QSeries)⁻¹)^(4*r+8*t+6*k)) = Bnl n l := by
  have hle : 2*(l+1) ≤ 4*n := by omega
  have e : 4*r+8*t+6*k = 2*(l+1)+(4*n-2-2*l) := by omega
  rw [e,pow_add ((1-X : QSeries)⁻¹) (2*(l+1)) (4*n-2-2*l)]
  have hu : (1-X : QSeries)*(1-X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have cancel : (1-X : QSeries)^(2*(l+1))*((1-X : QSeries)⁻¹)^(2*(l+1))=1 := by
    rw [← mul_pow,hu,one_pow]
  rw [show (1+X : QSeries)^(4*n+1)*(1-X)^(2*(l+1))*
      ((1-X : QSeries)⁻¹^(2*(l+1)) * (1-X : QSeries)⁻¹^(4*n-2-2*l)) =
      (1+X : QSeries)^(4*n+1) * (((1-X : QSeries)^(2*(l+1))*(1-X : QSeries)⁻¹^(2*(l+1)))*
        (1-X : QSeries)⁻¹^(4*n-2-2*l)) by ring, cancel, one_mul, P08.binomial_kernel_coeff]
  rfl

/-- The diagonal contribution of a term of the inner inversion. Exactly the
balanced powers of h survive, and the ordinary series contributes B(n,l). -/
theorem delta_term (n N r t k l : ℕ) (hN : r+t+k=N) (hl : l<N) :
    ((4*n).choose l : ℚ) *
      delta n (xMark^(r+2*t)*hMark^k*qMark^(t+(N-1-l))*
        (1+qMark)^(4*n+1)*(1-qMark)^(2*(l+1))*
        (invOfUnit (1-qMark) 1)^(4*r+8*t+6*k)) =
      if 2*(k/2)=k ∧ r+2*t+3*(k/2)=n then (k.choose (k/2):ℚ)*Bnl n l else 0 := by
  let g : QSeries := (1+X)^(4*n+1)*(1-X)^(2*(l+1))*((1-X)⁻¹)^(4*r+8*t+6*k)
  have hg : axis g = (1+qMark)^(4*n+1)*(1-qMark)^(2*(l+1))*
      (invOfUnit (1-qMark) 1)^(4*r+8*t+6*k) := by
    simp only [g,map_mul,map_pow,map_add,map_sub,map_one,axis_X,axis_inv]
  rw [show xMark^(r+2*t)*hMark^k*qMark^(t+(N-1-l))*
        (1+qMark)^(4*n+1)*(1-qMark)^(2*(l+1))*(invOfUnit (1-qMark) 1)^(4*r+8*t+6*k) =
      xMark^(r+2*t)*hMark^k*qMark^(t+(N-1-l))*axis g by rw [hg]; ring, delta_sparse]
  by_cases he : 2*(k/2)=k ∧ r+2*t+3*(k/2)=n
  · rw [if_pos he, if_pos (by omega), show n-k/2-(t+(N-1-l))=l+1 by omega, mul_left_comm]
    rw [show ((4*n).choose l:ℚ)*coeff (l+1) g=Bnl n l from radial_Bnl n l r t k (by omega) (by omega)]
  · rw [if_neg he, if_neg (by omega), mul_zero]

end P09.WalkKernel
