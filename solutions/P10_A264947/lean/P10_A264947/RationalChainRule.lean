import P10_A264947.RationalEvaluation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.BigOperators.Field

/-! Along a differentiable curve the derivative of a regular rational
function is the directional derivative in its free parameters. -/
namespace P10_A264947.Type4.RationalChart
open MvPolynomial Finset Filter
open scoped Topology

noncomputable section

theorem parameterDeriv_poly (i : Fin 3) (a : R) :
    parameterDeriv i (algebraMap R F a) = algebraMap R F (pderiv i a) := extend_algebraMap _ _

theorem poly_derivative (a : R) (q : ℝ → Fin 3 → ℂ) (dq : Fin 3 → ℂ) (x : ℝ)
    (hq : ∀ j, HasDerivAt (fun t => q t j) (dq j) x) :
    HasDerivAt (fun t => aeval (q t) a)
      (∑ j, aeval (q x) (pderiv j a) * dq j) x := by
  induction a using MvPolynomial.induction_on with
  | C c => simpa using (hasDerivAt_const x c)
  | add a b ha hb =>
    simpa only [map_add,add_mul,sum_add_distrib,Pi.add_def] using ha.add hb
  | mul_X a i ha =>
    have hg : (∑ j, aeval (q x) (pderiv j (a*X i)) * dq j) =
        (∑ j, aeval (q x) (pderiv j a)*dq j)*q x i + aeval (q x) a*dq i := by
      simp only [pderiv_mul, map_add, map_mul, aeval_X,add_mul,sum_add_distrib]
      congr 1
      · rw [sum_mul]
        apply sum_congr rfl
        intro j _
        ring
      · simp [pderiv_X,Pi.single_apply,apply_ite]
    rw [hg]
    simpa only [map_mul,aeval_X,Pi.mul_def] using ha.mul (hq i)

private theorem quotient_value {q : Fin 3 → ℂ} {f : F} {a b : R}
    (hb : aeval q b ≠ 0) (he : f*algebraMap R F b=algebraMap R F a) :
    HasValue q f (aeval q a/aeval q b) :=
  ⟨a,b,hb,he,div_mul_cancel₀ _ hb⟩

private theorem partial_quotient {q : Fin 3 → ℂ} {f : F} {a b : R}
    (hb : aeval q b ≠ 0) (he : f*algebraMap R F b=algebraMap R F a) (i : Fin 3) :
    HasValue q (parameterDeriv i f)
      ((aeval q (pderiv i a)*aeval q b-aeval q a*aeval q (pderiv i b))/(aeval q b)^2) := by
  have h := congrArg (parameterDeriv i) he
  simp only [Derivation.leibniz,smul_eq_mul,parameterDeriv_poly] at h
  refine ⟨pderiv i a*b-a*pderiv i b,b^2,?_,?_,?_⟩
  · simpa only [map_pow] using pow_ne_zero 2 hb
  · simp only [map_pow,map_sub,map_mul]
    linear_combination (algebraMap R F b)*h - (algebraMap R F (pderiv i b))*he
  · simp only [map_pow,map_sub,map_mul,div_mul_cancel₀ _ (pow_ne_zero _ hb)]

theorem regularAt_partial {q : Fin 3 → ℂ} {f : F} (hf : f ∈ regularAt q) (i : Fin 3) :
    parameterDeriv i f ∈ regularAt q := by
  obtain ⟨_,a,b,hb,he,_⟩ := hf
  exact ⟨_,partial_quotient hb he i⟩

theorem valueAt_derivative (q : ℝ → Fin 3 → ℂ) (dq : Fin 3 → ℂ) (x : ℝ) (f : F)
    (hf : f ∈ regularAt (q x)) (hq : ∀ j, HasDerivAt (fun t => q t j) (dq j) x) :
    HasDerivAt (fun t => valueAt (q t) f) (∑ i, valueAt (q x) (parameterDeriv i f)*dq i) x := by
  obtain ⟨_,a,b,hb,he,_⟩ := hf
  have hA := poly_derivative a q dq x hq
  have hB := poly_derivative b q dq x hq
  have hd := hA.div hB hb
  have hv (i : Fin 3) := (partial_quotient hb he i).value_eq
  have scalar : (∑ i, valueAt (q x) (parameterDeriv i f)*dq i) =
      ((∑ i, aeval (q x) (pderiv i a)*dq i)*aeval (q x) b -
        aeval (q x) a*(∑ i, aeval (q x) (pderiv i b)*dq i))/(aeval (q x) b)^2 := by
    simp_rw [hv]
    rw [sum_mul,mul_sum,← sum_sub_distrib, sum_div]
    apply sum_congr rfl
    intro i _
    ring
  rw [scalar]
  apply hd.congr_of_eventuallyEq
  filter_upwards [hB.continuousAt.tendsto.eventually_ne hb] with t ht
  exact (quotient_value ht he).value_eq

end
end P10_A264947.Type4.RationalChart
