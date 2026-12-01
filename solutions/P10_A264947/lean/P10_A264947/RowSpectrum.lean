import P10_A264947.RowPolynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-! Specialization of the row content polynomial and its four spectral modes. -/
namespace P10_A264947.RowSpectrum
open Finset

variable {K : Type*} [CommSemiring K]

private def weightHom (w : Fin 4 → K) : Multiplicative ColorContent →* K where
  toFun e := ∏ i, w i ^ e.toAdd i
  map_one' := by simp
  map_mul' e f := by
    change (∏ i, w i ^ (e.toAdd i + f.toAdd i)) = _
    simp only [pow_add, prod_mul_distrib]

noncomputable def evaluate (w : Fin 4 → K) : ContentPolynomial →ₐ[ℕ] K :=
  AddMonoidAlgebra.lift ℕ K _ (weightHom w)

@[simp] theorem evaluate_single (w : Fin 4 → K) (e : ColorContent) (c : ℕ) :
    evaluate w (AddMonoidAlgebra.single e c) = c * ∏ i, w i ^ e i := by
  simp [evaluate, AddMonoidAlgebra.lift_single, weightHom, nsmul_eq_mul]

private lemma evaluate_color (w : Fin 4 → K) (v : Fin 4) : evaluate w (colorVariable v) = w v := by
  rw [colorVariable, evaluate_single, Nat.cast_one, one_mul, Finset.prod_eq_single v]
  · simp
  · intro j _ h; simp [Ne.symm h]
  · simp

private def step (w z : Fin 4 → K) : Fin 4 → K :=
  ![w 0*(z 1+z 2+z 3),w 1*(z 0+z 2+z 3),w 2*(z 0+z 1+z 3),w 3*(z 0+z 1+z 2)]

private noncomputable def heads (w : Fin 4 → K) (n : ℕ) (i : Fin 4) := evaluate w (headPolynomial n i)

private lemma heads_zero (w : Fin 4 → K) : heads w 0 = w := by
  funext i
  rw [heads, headPolynomial_zero, evaluate_color]

private lemma heads_succ (w : Fin 4 → K) (n : ℕ) : heads w (n+1) = step w (heads w n) := by
  funext i
  rw [heads, headPolynomial_succ, map_mul, map_sum, evaluate_color]
  change w i * (∑ j ∈ univ.erase i, heads w n j) = step w (heads w n) i
  have he : univ.erase i = univ.filter (fun j => j ≠ i) := by ext j; simp
  rw [he, sum_filter, Fin.sum_univ_four]
  fin_cases i <;> simp +decide [step]

private def total (z : Fin 4 → K) := z 0 + z 1 + z 2 + z 3

private lemma row_head (w : Fin 4 → K) (n : ℕ) :
    evaluate w (rowPolynomial (n+1)) = total (heads w n) := by
  rw [sum_headPolynomial, map_sum, Fin.sum_univ_four]
  rfl

def e1 (w : Fin 4 → K) := total w
def e2 (w : Fin 4 → K) := w 0*w 1+w 0*w 2+w 0*w 3+w 1*w 2+w 1*w 3+w 2*w 3
def e3 (w : Fin 4 → K) := w 0*w 1*w 2+w 0*w 1*w 3+w 0*w 2*w 3+w 1*w 2*w 3
def e4 (w : Fin 4 → K) := w 0*w 1*w 2*w 3

private lemma step_four (w z : Fin 4 → K) :
    total (step w (step w (step w (step w z)))) =
      e2 w * total (step w (step w z)) + 2*e3 w*total (step w z) + 3*e4 w*total z := by
  simp [total,step, e2,e3,e4]
  ring!

/-- The quartic denominator of the row generating function, valid from row length one. -/
theorem row_rec (w : Fin 4 → K) (n : ℕ) :
    evaluate w (rowPolynomial (n+5)) =
      e2 w * evaluate w (rowPolynomial (n+3)) + 2*e3 w * evaluate w (rowPolynomial (n+2)) +
      3*e4 w * evaluate w (rowPolynomial (n+1)) := by
  change evaluate w (rowPolynomial ((n+4)+1)) = _
  rw [row_head, show n+3=(n+2)+1 by omega, row_head, show n+2=(n+1)+1 by omega, row_head, row_head,
    show n+4=n+1+1+1+1 by omega]
  simp only [heads_succ]
  exact step_four w (heads w n)

private lemma row_init (w : Fin 4 → K) :
    evaluate w (rowPolynomial 1) = e1 w ∧
    evaluate w (rowPolynomial 2) = 2*e2 w ∧
    evaluate w (rowPolynomial 3) = e1 w*e2 w + 3*e3 w ∧
    evaluate w (rowPolynomial 4) = 2*(e2 w)^2+2*e1 w*e3 w+4*e4 w := by
  rw [row_head w 0, row_head w 1, row_head w 2, row_head w 3,
    heads_succ w 2, heads_succ w 1, heads_succ w 0, heads_zero]
  refine ⟨?_,?_,?_,?_⟩ <;> simp [step, total,e1,e2,e3,e4] <;> ring!


section Spectral

variable {F : Type*} [Field F]

/-- Product of the three differences from one root to the other roots. -/
def rootDen (l : Fin 4 → F) (i : Fin 4) : F :=
  match i.val with
  | 0 => (l 0-l 1)*(l 0-l 2)*(l 0-l 3)
  | 1 => (l 1-l 0)*(l 1-l 2)*(l 1-l 3)
  | 2 => (l 2-l 0)*(l 2-l 1)*(l 2-l 3)
  | _ => (l 3-l 0)*(l 3-l 1)*(l 3-l 2)

private def moment (l : Fin 4 → F) (n : ℕ) := ∑ i, l i ^ n / rootDen l i

private def vand (l : Fin 4 → F) :=
  (l 0-l 1)*(l 0-l 2)*(l 0-l 3)*(l 1-l 2)*(l 1-l 3)*(l 2-l 3)

private def cofactor (l : Fin 4 → F) (i : Fin 4) : F :=
  match i.val with
  | 0 => (l 1-l 2)*(l 1-l 3)*(l 2-l 3)
  | 1 => -(l 0-l 2)*(l 0-l 3)*(l 2-l 3)
  | 2 => (l 0-l 1)*(l 0-l 3)*(l 1-l 3)
  | _ => -(l 0-l 1)*(l 0-l 2)*(l 1-l 2)

private lemma moment_init (l : Fin 4 → F) (hl : Function.Injective l) (k : Fin 4) :
    moment l k = if k=3 then 1 else 0 := by
  have nd (i j : Fin 4) (h : i ≠ j) : l i-l j ≠ 0 := sub_ne_zero.mpr (hl.ne h)
  have hV : vand l ≠ 0 := by
    unfold vand
    repeat' apply mul_ne_zero
    all_goals apply nd <;> decide
  have ec (i : Fin 4) : cofactor l i * rootDen l i = vand l := by
    fin_cases i <;> norm_num [cofactor,rootDen,vand] <;> ring!
  have hd (i : Fin 4) : rootDen l i ≠ 0 := by
    intro h
    exact hV ((ec i).symm.trans (by rw [h, mul_zero]))
  have hi (i : Fin 4) : (rootDen l i)⁻¹ = cofactor l i / vand l := by
    apply (eq_div_iff hV).mpr
    rw [← ec i]
    field_simp [hd i]
  unfold moment
  simp only [div_eq_mul_inv, hi]
  simp only [← mul_assoc, ← sum_mul]
  have hex : (∑ i, l i ^ (k:ℕ) * cofactor l i) = if k=3 then vand l else 0 := by
    fin_cases k <;> simp +decide [cofactor,vand,Fin.sum_univ_four] <;> ring!
  rw [hex]
  split <;> simp [hV]

def modes (w l : Fin 4 → F) (i : Fin 4) :=
  (e1 w*l i^3+2*e2 w*l i^2+3*e3 w*l i+4*e4 w)/rootDen l i

private def seq (a l : Fin 4 → F) (n : ℕ) := ∑ i, a i * l i^n

private lemma root_rec (w l a : Fin 4 → F)
    (hr : ∀ i, l i^4 = e2 w*l i^2 + 2*e3 w*l i + 3*e4 w) (n : ℕ) :
    seq a l (n+4) = e2 w * seq a l (n+2) + 2*e3 w * seq a l (n+1) + 3*e4 w * seq a l n := by
  simp only [seq,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [pow_add, hr, pow_add, pow_succ]
  ring

private lemma moments_rec (w l : Fin 4 → F)
    (hr : ∀ i, l i^4 = e2 w*l i^2 + 2*e3 w*l i + 3*e4 w) (n : ℕ) :
    moment l (n+4) = e2 w * moment l (n+2) + 2*e3 w * moment l (n+1) + 3*e4 w * moment l n := by
  simpa only [seq,moment, div_eq_mul_inv, mul_comm (rootDen l _)⁻¹] using
    root_rec w l (fun i => (rootDen l i)⁻¹) hr n

private lemma seq_moment (w l : Fin 4 → F) (n : ℕ) :
    seq (modes w l) l n = e1 w*moment l (n+3)+2*e2 w*moment l (n+2)+
      3*e3 w*moment l (n+1)+4*e4 w*moment l n := by
  simp only [seq,modes,moment,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [pow_add]
  ring

/-- The specialized row polynomial as four geometric progressions. The modes
carry one factor of their root, so the exponent is n for a row of length n+1. -/
theorem row_spectral (w l : Fin 4 → F) (hl : Function.Injective l)
    (hr : ∀ i, l i^4 = e2 w*l i^2 + 2*e3 w*l i + 3*e4 w) (n : ℕ) :
    evaluate w (rowPolynomial (n+1)) = ∑ i, modes w l i * l i ^ n := by
  change _ = seq (modes w l) l n
  have hm0 : moment l 0 = 0 := moment_init l hl 0
  have hm1 : moment l 1 = 0 := moment_init l hl 1
  have hm2 : moment l 2 = 0 := moment_init l hl 2
  have hm3 : moment l 3 = 1 := moment_init l hl 3
  have hm4 : moment l 4 = 0 := by simpa [hm0,hm1,hm2] using moments_rec w l hr 0
  have hm5 : moment l 5 = e2 w := by simpa [hm1,hm2,hm3] using moments_rec w l hr 1
  have hm6 : moment l 6 = 2*e3 w := by simpa [hm2,hm3,hm4] using moments_rec w l hr 2
  obtain ⟨h0,h1,h2,h3⟩ := row_init w
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|_|_|n
    · simpa [seq_moment,hm0,hm1,hm2,hm3] using h0
    · simpa [seq_moment,hm1,hm2,hm3,hm4] using h1
    · simpa [seq_moment,hm2,hm3,hm4,hm5] using h2
    · rw [seq_moment]
      norm_num [hm3,hm4,hm5,hm6]
      rw [h3]
      ring
    · rw [row_rec, root_rec w l _ hr]
      rw [ih (n+2) (by omega), ih (n+1) (by omega), ih n (by omega)]




/-- The five multinomial classes, in the order 4, 31, 22, 211, 1111. -/
noncomputable def fourthParts (z : Fin 4 → K) : Fin 5 → K := ![
  ∑ i, z i^4,
  4 * ∑ i, ∑ j, if i ≠ j then z i^3*z j else 0,
  6 * ∑ i, ∑ j, if i<j then z i^2*z j^2 else 0,
  12 * ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j<k then z i^2*z j*z k else 0,
  24 * ∏ i, z i]

theorem sum_fourthParts (z : Fin 4 → K) : (∑ i, z i)^4 = ∑ j, fourthParts z j := by
  simp +decide [fourthParts, Fin.sum_univ_five, Fin.sum_univ_four, Fin.prod_univ_four]
  ring!

/-- Fourth-power split of the row polynomial itself at each specialization with simple roots. -/
theorem row_fourth_spectral (w l : Fin 4 → F) (hl : Function.Injective l)
    (hr : ∀ i, l i^4 = e2 w*l i^2 + 2*e3 w*l i + 3*e4 w) (n : ℕ) :
    evaluate w (rowPolynomial (n+1)^4) = ∑ j, fourthParts (fun i => modes w l i * l i ^ n) j := by
  rw [map_pow, row_spectral w l hl hr, sum_fourthParts]

open Polynomial in
theorem root_poly (w l : Fin 4 → F) (hl : Function.Injective l)
    (hr : ∀ i, l i^4 = e2 w*l i^2 + 2*e3 w*l i + 3*e4 w) :
    (X^4 - (C (e2 w)*X^2+C (2*e3 w)*X+C (3*e4 w)) : F[X]) =
      ∏ i, (X-C (l i)) := by
  classical
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (univ.image l)
  · rw [card_image_of_injective _ hl, card_univ, Fintype.card_fin, Fin.prod_univ_four]
    ring_nf
    compute_degree <;> norm_num
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (mem_univ i) (by simp)]
    simp [hr i]

theorem root_product (w l : Fin 4 → F) (hl : Function.Injective l)
    (hr : ∀ i, l i^4 = e2 w*l i^2 + 2*e3 w*l i + 3*e4 w) :
    ∏ i, l i = -3*e4 w := by
  have h := congrArg (Polynomial.eval 0) (root_poly w l hl hr)
  simpa [Fin.prod_univ_four, neg_mul] using h.symm

/-- The fully distinct-root component is a geometric progression. -/
theorem type1111 (w l : Fin 4 → F) (hl : Function.Injective l)
    (hr : ∀ i, l i^4 = e2 w*l i^2 + 2*e3 w*l i + 3*e4 w) (hnorm : e4 w=1) (n : ℕ) :
    fourthParts (fun i => modes w l i * l i^n) 4 = (24*∏ i, modes w l i)*(-3)^n := by
  change 24 * (∏ i, modes w l i * l i^n) = _
  rw [prod_mul_distrib, prod_pow, root_product w l hl hr, hnorm, mul_one, mul_assoc]

/-- Partial-fraction amplitude for row length n (rather than n+1). -/
def amplitude (w l : Fin 4 → F) (i : Fin 4) := modes w l i / l i

theorem row_amplitudes (w l : Fin 4 → F) (hl : Function.Injective l)
    (hr : ∀ i, l i^4 = e2 w*l i^2 + 2*e3 w*l i + 3*e4 w) (hnz : ∀ i, l i ≠ 0)
    (n : ℕ) : evaluate w (rowPolynomial (n+1)) = ∑ i, amplitude w l i * l i^(n+1) := by
  rw [row_spectral w l hl hr]
  refine sum_congr rfl fun i _ => ?_
  rw [amplitude,pow_succ]
  field_simp [hnz i]

/-- For a cubic, its leading coefficient is the sum of its evaluations divided
by the products of root differences. -/
theorem cubic_residue (l : Fin 4 → F) (hl : Function.Injective l) (c : Fin 4 → F) :
    (∑ i, (c 0+c 1*l i+c 2*l i^2+c 3*l i^3)/rootDen l i) = c 3 := by
  have he : (∑ i, (c 0+c 1*l i+c 2*l i^2+c 3*l i^3)/rootDen l i) =
      c 0*moment l 0+c 1*moment l 1+c 2*moment l 2+c 3*moment l 3 := by
    simp only [moment, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have h0 : moment l 0 = 0 := moment_init l hl 0
  have h1 : moment l 1 = 0 := moment_init l hl 1
  have h2 : moment l 2 = 0 := moment_init l hl 2
  have h3 : moment l 3 = 1 := moment_init l hl 3
  simp [he,h0,h1,h2,h3]

open Polynomial in
theorem rootDen_derivative (w l : Fin 4 → F) (hl : Function.Injective l)
    (hr : ∀ i, l i^4 = e2 w*l i^2 + 2*e3 w*l i + 3*e4 w) (i : Fin 4) :
    rootDen l i = 4*l i^3-2*e2 w*l i-2*e3 w := by
  have h := congrArg (fun p : F[X] => p.derivative.eval (l i)) (root_poly w l hl hr)
  fin_cases i <;> simp [Fin.prod_univ_four,Polynomial.derivative_mul, Polynomial.derivative_pow] at h <;>
    norm_num [rootDen] <;> linear_combination (norm := ring_nf!) -h


end Spectral

end P10_A264947.RowSpectrum
