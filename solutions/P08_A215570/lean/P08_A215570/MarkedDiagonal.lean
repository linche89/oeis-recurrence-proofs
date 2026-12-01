import P08_A215570.Excursion
import P08_A215570.HeightSeries
import P08_A215570.BallotWalk
import P08_A215570.BinomialKernel
import P08_A215570.Positive
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

/-!
# Diagonal of the marked excursion kernel

Only b and c occur in the factor (b+ac)(c+db), with total b,c-degree two. A
diagonal of index n therefore uses exactly n such factors. Both binomial
choices must be equal, contributing choose(n,j)². Powers of ad account for
the remaining steps and reduce the extraction to one variable.
-/

namespace P08.MarkedDiagonal

open PowerSeries Finset
abbrev R := MvPolynomial (Fin 4) ℚ
abbrev S := PowerSeries R
abbrev QSeries := PowerSeries ℚ

/-- The exponent vector of the four marked steps in the order +2,+1,−1,−2. -/
noncomputable def exp4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

private lemma exp4_add (a b c d i j k l : ℕ) :
    exp4 a b c d + exp4 i j k l = exp4 (a+i) (b+j) (c+k) (d+l) := by
  ext x
  fin_cases x <;> simp +decide [exp4]

private lemma exp4_eq_iff (a b c d i j k l : ℕ) :
    exp4 a b c d = exp4 i j k l ↔ a=i ∧ b=j ∧ c=k ∧ d=l := by
  constructor
  · intro h
    have z (x : Fin 4) := DFunLike.congr_fun h x
    have h0 := z 0
    have h1 := z 1
    have h2 := z 2
    have h3 := z 3
    simp +decide [exp4] at h0 h1 h2 h3
    exact ⟨h0,h1,h2,h3⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

/-- A marked monomial also carries its total degree in the length variable. -/
noncomputable def block (a b c d : ℕ) : S :=
  C (MvPolynomial.monomial (exp4 a b c d) 1) * X ^ (a+b+c+d)

lemma block_mul (a b c d i j k l : ℕ) :
    block a b c d * block i j k l = block (a+i) (b+j) (c+k) (d+l) := by
  unfold block
  rw [mul_mul_mul_comm, ← map_mul, MvPolynomial.monomial_mul, one_mul, exp4_add, ← pow_add]
  congr 2
  omega

lemma block_pow (a b c d m : ℕ) :
    block a b c d ^ m = block (m*a) (m*b) (m*c) (m*d) := by
  induction m with
  | zero => simp [block, exp4]
  | succ m ih => simp only [pow_succ, ih, block_mul, Nat.succ_mul]

noncomputable def T : S := block 1 0 0 1
private lemma T_zero : T.constantCoeff = 0 := by simp [T, block]
private lemma T_subst : HasSubst T := HasSubst.of_constantCoeff_zero T_zero

noncomputable def axis : QSeries →ₐ[ℚ] S := substAlgHom T_subst

private lemma axis_coeff (f : QSeries) (e : ℕ) :
    coeff e (axis f) = if e%2=0 then MvPolynomial.monomial (exp4 (e/2) 0 0 (e/2)) (coeff (e/2) f) else 0 := by
  rw [axis, coe_substAlgHom, coeff_subst' T_subst, finsum_eq_single _ (e/2)]
  · simp only [T, block_pow, Nat.mul_one, Nat.mul_zero]
    simp only [block, add_zero, coeff_C_mul_X_pow]
    by_cases h : e%2 = 0
    · rw [if_pos (show e=e/2+e/2 by omega), if_pos h, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    · rw [if_neg (show e ≠ e/2+e/2 by omega), if_neg h, smul_zero]
  · intro j hj
    simp only [T, block_pow, Nat.mul_one, Nat.mul_zero]
    simp only [block, add_zero, coeff_C_mul_X_pow]
    rw [if_neg (by omega), smul_zero]

noncomputable def diagonal (n : ℕ) (f : S) : ℚ :=
  MvPolynomial.coeff (exp4 n n n n) (coeff (4*n) f)

lemma block_axis_diag (n a b c d : ℕ) (f : QSeries) :
    diagonal n (block a b c d * axis f) =
      if b=n ∧ c=n ∧ a=d ∧ a ≤ n then coeff (n-a) f else 0 := by
  unfold diagonal block
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split
  · rename_i hs
    rw [axis_coeff]
    split
    · rename_i he
      simp only [MvPolynomial.monomial_mul, one_mul, exp4_add, MvPolynomial.coeff_monomial, exp4_eq_iff, Nat.add_zero]
      have hc : (a + (4*n-(a+b+c+d))/2 = n ∧ b=n ∧ c=n ∧ d + (4*n-(a+b+c+d))/2 = n) ↔
          (b=n ∧ c=n ∧ a=d ∧ a ≤ n) := by omega
      simp only [hc]
      split
      · rw [show (4*n-(a+b+c+d))/2 = n-a by omega]
      · rfl
    · rw [mul_zero, MvPolynomial.coeff_zero]
      split_ifs <;> first | omega | rfl
  · rw [mul_zero, MvPolynomial.coeff_zero]
    split_ifs <;> first | omega | rfl


private noncomputable def radial (p q : ℕ) : QSeries := (1 + X)^p * ((1-X)⁻¹)^q

lemma axis_X : axis X = T := by rw [axis, coe_substAlgHom, subst_X T_subst]

lemma axis_inv : axis ((1-X)⁻¹) = invOfUnit (1-T) 1 := by
  have h : (1-T) * axis ((1-X)⁻¹) = 1 := by
    rw [← axis_X, ← map_one axis, ← map_sub, ← map_mul]
    simp [PowerSeries.mul_inv_cancel]
  have h' : (1-T) * invOfUnit (1-T) 1 = 1 :=
    mul_invOfUnit _ 1 (by simp [T_zero])
  calc
    _ = axis ((1-X)⁻¹) * ((1-T) * invOfUnit (1-T) 1) := by rw [h', mul_one]
    _ = ((1-T) * axis ((1-X)⁻¹)) * invOfUnit (1-T) 1 := by ring
    _ = _ := by rw [h, one_mul]

private lemma axis_radial (p q : ℕ) : axis (radial p q) =
    (1+T)^p * (invOfUnit (1-T) 1)^q := by simp only [radial, map_mul, map_pow, map_add, map_one, axis_X, axis_inv]

private lemma expand_three (a inv p q r s : S) (m : ℕ) :
    (a + (q+p)*(s+r)*inv^2)^m =
    ∑ k ∈ range (m+1), ∑ j ∈ range (k+1), ∑ l ∈ range (k+1),
      (p^j*q^(k-j))*(r^l*s^(k-l))*(a^(m-k)*inv^(2*k)) *
        ((m.choose k : S) * (k.choose j : S) * (k.choose l : S)) := by
  rw [add_comm a, add_pow]
  apply sum_congr rfl
  intro k _
  rw [mul_pow, mul_pow, ← pow_mul, add_comm q p, add_pow p q, add_comm s r, add_pow r s]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

private noncomputable def model : S :=
  1 + T + (block 0 1 0 0 + block 1 0 1 0) * (block 0 0 1 0 + block 0 1 0 1) *
    (invOfUnit (1-T) 1)^2

private lemma model_pow (m : ℕ) : model ^ m =
    ∑ k ∈ range (m+1), ∑ j ∈ range (k+1), ∑ l ∈ range (k+1),
      (block j (k-j+l) (j+(k-l)) l * axis (radial (m-k) (2*k))) *
        ((m.choose k : S) * (k.choose j : S) * (k.choose l : S)) := by
  rw [model, expand_three]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  simp only [block_pow, block_mul, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add, axis_radial]

lemma diag_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → S) :
    diagonal n (∑ i ∈ s, f i) = ∑ i ∈ s, diagonal n (f i) := by
  simp only [diagonal, map_sum, MvPolynomial.coeff_sum]

lemma diag_mul_nat (n c : ℕ) (f : S) : diagonal n (f*(c:S)) = diagonal n f * c := by
  have hc : (c:S) = C (MvPolynomial.C (c:ℚ)) := by simp
  unfold diagonal
  conv_lhs => rw [mul_comm f, hc, coeff_C_mul, MvPolynomial.coeff_C_mul]
  exact mul_comm _ _

private lemma diag_mul_weights (n c d e : ℕ) (f : S) :
    diagonal n (f*((c:S)*d*e)) = diagonal n f * ((c:ℚ)*d*e) := by
  simpa only [Nat.cast_mul] using diag_mul_nat n (c*d*e) f

private lemma model_diag (n m : ℕ) (hm : n ≤ m) :
    diagonal n (model^m) = (m.choose n : ℚ) * ∑ j ∈ range (n+1),
      (n.choose j : ℚ)^2 * coeff (n-j) (radial (m-n) (2*n)) := by
  rw [model_pow]
  simp only [diag_sum, diag_mul_weights, block_axis_diag]
  rw [sum_eq_single n]
  · rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [sum_eq_single j]
    · simp [show n-j+j=n by omega, show j+(n-j)=n by omega, hj']
      ring
    · intro l _ hl
      rw [if_neg (by omega), zero_mul]
    · intro h; exact (h hj).elim
  · intro k hk hkn
    apply sum_eq_zero
    intro j hj
    apply sum_eq_zero
    intro l hl
    have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    have hl' : l ≤ k := Nat.le_of_lt_succ (mem_range.mp hl)
    rw [if_neg (by omega), zero_mul]
  · intro h; exact (h (mem_range.mpr (by omega))).elim


private lemma model_eq_phi : model = WalkKernel.phi
    (MvPolynomial.X 0 : R) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) := by
  have ha : X*C (MvPolynomial.X 0 : R) = block 1 0 0 0 := by simp [block, exp4, MvPolynomial.X, mul_comm]
  have hb : X*C (MvPolynomial.X 1 : R) = block 0 1 0 0 := by simp [block, exp4, MvPolynomial.X, mul_comm]
  have hc : X*C (MvPolynomial.X 2 : R) = block 0 0 1 0 := by simp [block, exp4, MvPolynomial.X, mul_comm]
  have hd : X*C (MvPolynomial.X 3 : R) = block 0 0 0 1 := by simp [block, exp4, MvPolynomial.X, mul_comm]
  simp only [WalkKernel.phi, ha, hb, hc, hd, block_mul, model, T]

/-- The b,c degree selects n factors of (b+ac)(c+db). Its two binomial choices
must coincide on the diagonal of the four marked steps. -/
theorem extract_phi (n : ℕ) :
    MvPolynomial.coeff (exp4 n n n n) (coeff (4*n)
      ((WalkKernel.phi (MvPolynomial.X 0 : R) (MvPolynomial.X 1) (MvPolynomial.X 2)
          (MvPolynomial.X 3)) ^ (4*n+1))) =
    ((4*n+1).choose n : ℚ) * ∑ j ∈ range (n+1), (n.choose j : ℚ)^2 *
      coeff (n-j) ((1+X : QSeries)^(3*n+1) * ((1-X : QSeries)⁻¹)^(2*n)) := by
  rw [← model_eq_phi]
  change diagonal n _ = _
  rw [model_diag n _ (by omega), show 4*n+1-n=3*n+1 by omega]
  rfl


/-- The diagonal coefficient after inserting the n zero steps and the Lagrange factor. -/
theorem extract_phi_posA (n : ℕ) :
    ((5*n).choose n : ℚ) * (MvPolynomial.coeff (exp4 n n n n) (coeff (4*n)
      ((WalkKernel.phi (MvPolynomial.X 0 : R) (MvPolynomial.X 1) (MvPolynomial.X 2)
          (MvPolynomial.X 3)) ^ (4*n+1))) / (4*(n:ℚ)+1)) = posA n := by
  rw [extract_phi]
  simp only [binomial_kernel_coeff, posA]
  have hnat := Nat.choose_mul_factorial_mul_factorial (show n  ≤  4*n+1 by omega)
  rw [show 4*n+1-n=3*n+1 by omega, Nat.factorial_succ (4*n)] at hnat
  have hrat : ((4*n+1).choose n : ℚ) * n.factorial * (3*n+1).factorial =
      (4*(n:ℚ)+1) * (4*n).factorial := by exact_mod_cast hnat
  have pref : ((4*n+1).choose n : ℚ) / (4*(n:ℚ)+1) =
      (4*n).factorial / ((n.factorial:ℚ)*(3*n+1).factorial) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    linear_combination hrat
  linear_combination ((5*n).choose n : ℚ) *
    (∑ j ∈ range (n+1), (n.choose j : ℚ)^2 *
      ∑ i ∈ range (n-j+1), ((3*n+1).choose i : ℚ) * (2*n+(n-j-i)-1).choose (n-j-i)) * pref


@[simp] theorem exp4_diagonal_apply (n : ℕ) (i : Fin 4) : exp4 n n n n i = n := by
  fin_cases i <;> simp +decide [exp4]

end P08.MarkedDiagonal

namespace P08
open MarkedDiagonal PowerSeries

/-- The original ballot count equals the positive formula for every multiplicity. -/
theorem ballot_eq_posA (n : ℕ) : (a n : ℚ) = posA n := by
  rw [a_eq_fourStepCoeff, Nat.cast_mul, ← extract_phi_posA]
  congr 1
  have hexp : exp4 n n n n = Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n) := by
    ext i
    simp
  have h := height_zero_lagrange (4*n)
  have hscalar : (↑(4*n : ℕ) + 1 : WalkWeights) = MvPolynomial.C (4*(n:ℚ)+1) := by
    rw [map_add, map_mul, map_one, map_natCast, show MvPolynomial.C (4:ℚ) = (4:R) from map_ofNat _ _]
    push_cast
    rfl
  rw [hscalar] at h
  have eqn := congrArg (MvPolynomial.coeff (exp4 n n n n)) h
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at eqn
  apply (eq_div_iff (by positivity)).mpr
  rw [← hexp]
  simpa only [Nat.coe_castRingHom, mul_comm] using eqn

end P08
