import P09_A215562.Defs

namespace P09
open Finset

/-- Remove the linear weight and extend the summand by zero beyond its support. -/
def supportedV (α : ℚ) (m l : ℕ) : ℚ :=
  if l < m then U α m l / (4*(m : ℚ)-3-3*l) else 0

private def F (n : ℕ) : ℚ := n.factorial
private lemma F_pos (n : ℕ) : 0 < F n := by unfold F; positivity
private lemma F_succ (n : ℕ) : F (n+1) = (n+1 : ℚ) * F n := by
  simp [F, Nat.factorial_succ]

private theorem choose_F {k n : ℕ} (h : k ≤ n) :
    (n.choose k : ℚ) = F n / (F k * F (n-k)) := by
  apply (eq_div_iff (mul_pos (F_pos _) (F_pos _)).ne').2
  rw [← mul_assoc]
  unfold F
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

/-- The ordinary factorial factor after cancellation of both binomial coefficients. -/
private def weight (m l : ℕ) : ℚ :=
  2 ^ (2*l + 3) * F m ^ 2 * F (2*m-2-l) ^ 2 /
    (F l * F (4*m-l) * F (m-1-l) ^ 2)

private theorem supportedV_inside (α : ℚ) {m l : ℕ} (h : l < m) :
    supportedV α m l = weight m l * gbin (2*m+α) (l+2) := by
  have hm : 0 < m := by omega
  have hmq : 0 < (m : ℚ) := by exact_mod_cast hm
  have hml : (l : ℚ) + 1 ≤ m := by exact_mod_cast h
  have d : 0 < 4*(m : ℚ)-3-3*l := by linarith
  have e : 0 < 2*(m : ℚ)-1-l := by linarith
  have e1 : 2*m-1-l-(m-1-l) = m := by omega
  have e2 : F (2*m-1-l) = (2*(m : ℚ)-1-l) * F (2*m-2-l) := by
    rw [show 2*m-1-l = (2*m-2-l)+1 by omega, F_succ]
    congr 1
    exact_mod_cast (show ((2*m-2-l : ℕ) : ℤ)+1 = 2*(m:ℤ)-1-l by omega)
  unfold supportedV U W weight
  rw [if_pos h, choose_F (show l ≤ 4*m by omega),
    choose_F (show m-1-l ≤ 2*m-1-l by omega), e1, e2]
  change F m ^ 4 / F (4*m) * _ * _ / _ = _
  field_simp (disch := first | exact d.ne' | exact e.ne' | exact (F_pos _).ne' | positivity | linarith)

private def falling (x : ℚ) (k : ℕ) : ℚ := ∏ i ∈ range k, (x - i)

private lemma gbin_horizontal (x : ℚ) (k : ℕ) :
    gbin x (k+1) = gbin x k * (x-k) / (k+1) := by
  simp only [gbin, prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private lemma gbin_left (x : ℚ) (k : ℕ) :
    gbin x k * (x+1) = gbin (x+1) k * (x+1-k) := by
  have h : falling (x+1) (k+1) = (x+1) * falling x k := by
    simp [falling, prod_range_succ', mul_comm]
  have h' : falling (x+1) (k+1) = falling (x+1) k * (x+1-k) := prod_range_succ _ _
  change (falling x k / _) * (x+1) = (falling (x+1) k / _) * (x+1-k)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (falling x k), ← h, h']

private lemma gbin_vertical (x : ℚ) (k : ℕ) :
    gbin x k * ((x+1)*(x+2)) = gbin (x+2) k * ((x+1-k)*(x+2-k)) := by
  have h1 := gbin_left x k
  have h2 := gbin_left (x+1) k
  rw [show x+1+1=x+2 by ring] at h2
  linear_combination (x+2)*h1 + (x+1-k)*h2

private lemma weight_hshift {m l : ℕ} (h : l+1 < m) :
    weight m (l+1) * (((l:ℚ)+1)*(2*m-2-l)^2) =
      weight m l * (4*(4*m-l)*(m-1-l)^2) := by
  have jl : (l : ℚ)+2 ≤ m := by exact_mod_cast h
  have hF1 : F (2*m-2-l) = (2*(m:ℚ)-2-l)*F (2*m-2-(l+1)) := by
    rw [show 2*m-2-l = (2*m-2-(l+1))+1 by omega, F_succ]
    congr 1
    exact_mod_cast (show ((2*m-2-(l+1) : ℕ) : ℤ)+1 = 2*(m:ℤ)-2-l by omega)
  have hF2 : F (4*m-l) = (4*(m:ℚ)-l)*F (4*m-(l+1)) := by
    rw [show 4*m-l = (4*m-(l+1))+1 by omega, F_succ]
    congr 1
    exact_mod_cast (show ((4*m-(l+1) : ℕ) : ℤ)+1 = 4*(m:ℤ)-l by omega)
  have hF3 : F (m-1-l) = ((m:ℚ)-1-l)*F (m-1-(l+1)) := by
    rw [show m-1-l = (m-1-(l+1))+1 by omega, F_succ]
    congr 1
    exact_mod_cast (show ((m-1-(l+1) : ℕ) : ℤ)+1 = (m:ℤ)-1-l by omega)
  unfold weight
  rw [hF1, hF2, hF3, F_succ, show 2*(l+1)+3 = (2*l+3)+2 by omega, pow_add]
  field_simp (disch := first | positivity | exact (F_pos _).ne' | linarith)
  ring

theorem supportedV_hshift (α : ℚ) (m l : ℕ) :
    supportedV α m (l+1) * (((l:ℚ)+1)*(l+3)*(2*m-2-l)^2) =
      supportedV α m l * (4*(4*m-l)*(m-1-l)^2*(2*m+α-2-l)) := by
  by_cases h : l+1 < m
  · rw [supportedV_inside α h, supportedV_inside α (show l < m by omega),
      show l+1+2=(l+2)+1 by omega, gbin_horizontal]
    push_cast
    have hw := weight_hshift h
    field_simp (disch := positivity)
    linear_combination (l+2+1 : ℚ) * gbin (2*m+α) (l+2) * (2*m+α-2-l) * hw
  · by_cases h' : l < m
    · have hw : (m:ℚ)-1-l = 0 := by exact_mod_cast (show (m:ℤ)-1-l=0 by omega)
      simp [supportedV, h, hw]
    · simp [supportedV, h, h']

private lemma weight_vshift {m l : ℕ} (h : l < m) :
    weight m l * (((m:ℚ)+1)^2*(2*m-1-l)^2*(2*m-l)^2) =
      weight (m+1) l * (((m:ℚ)-l)^2*(4*m+1-l)*(4*m+2-l)*(4*m+3-l)*(4*m+4-l)) := by
  have jq : (l:ℚ)+1 ≤ m := by exact_mod_cast h
  have hF1 : F (2*(m+1)-2-l) = ((2*(m:ℚ)-l)*(2*m-1-l))*F (2*m-2-l) := by
    rw [show 2*(m+1)-2-l=(2*m-2-l)+1+1 by omega, F_succ, F_succ]
    push_cast
    have hc : ((2*m-2-l : ℕ) : ℚ) = 2*(m:ℚ)-2-l := by
      exact_mod_cast (show ((2*m-2-l : ℕ) : ℤ)=2*(m:ℤ)-2-l by omega)
    rw [hc]
    ring
  have hF2 : F (4*(m+1)-l) =
      ((4*(m:ℚ)+1-l)*(4*m+2-l)*(4*m+3-l)*(4*m+4-l))*F (4*m-l) := by
    rw [show 4*(m+1)-l=(4*m-l)+1+1+1+1 by omega, F_succ, F_succ, F_succ, F_succ]
    push_cast
    have hc : ((4*m-l : ℕ) : ℚ) = 4*(m:ℚ)-l := by
      exact_mod_cast (show ((4*m-l : ℕ) : ℤ)=4*(m:ℤ)-l by omega)
    rw [hc]
    ring
  have hF3 : F ((m+1)-1-l) = ((m:ℚ)-l)*F (m-1-l) := by
    rw [show (m+1)-1-l = (m-1-l)+1 by omega, F_succ]
    congr 1
    exact_mod_cast (show ((m-1-l : ℕ) : ℤ)+1 = (m:ℤ)-l by omega)
  unfold weight
  rw [hF1, hF2, hF3, F_succ]
  field_simp (disch := first | positivity | exact (F_pos _).ne' | linarith)

theorem supportedV_vshift (α : ℚ) (m l : ℕ) :
    supportedV α m l * (((m:ℚ)+1)^2*(2*m+α+1)*(2*m+α+2)*(2*m-1-l)^2*(2*m-l)^2) =
      supportedV α (m+1) l * (((m:ℚ)-l)^2*(2*m+α-1-l)*(2*m+α-l)*
        (4*m+1-l)*(4*m+2-l)*(4*m+3-l)*(4*m+4-l)) := by
  by_cases h : l < m
  · rw [supportedV_inside α h, supportedV_inside α (show l < m+1 by omega)]
    have hw := weight_vshift h
    have hg := gbin_vertical (2*(m:ℚ)+α) (l+2)
    have eqm : 2*((m+1 : ℕ) : ℚ)+α = 2*m+α+2 := by push_cast; ring
    rw [eqm]
    push_cast at hg
    convert congrArg₂ (· * ·) hw hg using 1 <;> ring
  · by_cases he : l = m
    · subst l; simp [supportedV]
    · simp [supportedV, h, show ¬ l < m+1 by omega]

end P09
