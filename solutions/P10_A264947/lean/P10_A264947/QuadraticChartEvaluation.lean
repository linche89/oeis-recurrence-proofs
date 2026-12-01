import P10_A264947.QuadraticChartDerivatives
import P10_A264947.RationalChainRule
import Mathlib.Algebra.CharP.Algebra

namespace P10_A264947.QuadraticChart
open Type4.RationalChart QuadraticAlgebra Finset
noncomputable section

/-- Both rational coefficients are regular at the specified chart point.
Multiplication uses the regularity of the discriminant itself. -/
def localAlgebra (q : Fin 3 → ℂ) (δ : F) (hd : δ ∈ regularAt q) : Subalgebra ℂ (Cover δ) where
  carrier := {f | f.re ∈ regularAt q ∧ f.im ∈ regularAt q}
  zero_mem' := ⟨(regularAt q).zero_mem,(regularAt q).zero_mem⟩
  one_mem' := ⟨(regularAt q).one_mem,(regularAt q).zero_mem⟩
  add_mem' := fun f g => ⟨(regularAt q).add_mem f.1 g.1,(regularAt q).add_mem f.2 g.2⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨(regularAt q).add_mem ((regularAt q).mul_mem ha.1 hb.1)
      ((regularAt q).mul_mem ((regularAt q).mul_mem hd ha.2) hb.2),?_⟩
    simp only [im_mul,zero_mul,add_zero]
    exact (regularAt q).add_mem ((regularAt q).mul_mem ha.1 hb.2) ((regularAt q).mul_mem ha.2 hb.1)
  algebraMap_mem' c := ⟨(regularAt q).algebraMap_mem c,(regularAt q).zero_mem⟩

def sheetValue (q : Fin 3 → ℂ) (s : ℂ) {δ : F} (f : Cover δ) : ℂ :=
  valueAt q f.re + valueAt q f.im * s

def sheetHom (q : Fin 3 → ℂ) (δ : F) (s : ℂ) (hs : HasValue q δ (s^2)) :
    localAlgebra q δ ⟨_,hs⟩ →ₐ[ℂ] ℂ where
  toFun f := sheetValue q s f.val
  map_zero' := by
    have hz : HasValue q 0 0 := by simpa using HasValue.const q 0
    simp [sheetValue,hz.value_eq]
  map_one' := by
    have hz : HasValue q 0 0 := by simpa using HasValue.const q 0
    have ho : HasValue q 1 1 := by simpa using HasValue.const q 1
    simp [sheetValue,re_one,im_one,hz.value_eq,ho.value_eq]
  map_add' a b := by
    obtain ⟨a₀,a₁⟩ := a.property
    obtain ⟨b₀,b₁⟩ := b.property
    change valueAt q (a.val.re+b.val.re)+valueAt q (a.val.im+b.val.im)*s=_
    rw [((valueAt_spec a₀).add (valueAt_spec b₀)).value_eq,
      ((valueAt_spec a₁).add (valueAt_spec b₁)).value_eq]
    simp only [sheetValue]
    ring
  map_mul' a b := by
    obtain ⟨a₀,a₁⟩ := a.property
    obtain ⟨b₀,b₁⟩ := b.property
    change sheetValue q s (a.val*b.val)=_
    simp only [sheetValue,re_mul,im_mul,zero_mul,add_zero]
    rw [(((valueAt_spec a₀).mul (valueAt_spec b₀)).add ((hs.mul (valueAt_spec a₁)).mul
      (valueAt_spec b₁))).value_eq, (((valueAt_spec a₀).mul (valueAt_spec b₁)).add
      ((valueAt_spec a₁).mul (valueAt_spec b₀))).value_eq]
    ring
  commutes' c := by
    change valueAt q (algebraMap ℂ F c)+valueAt q 0*s=c
    have hz : HasValue q 0 0 := by simpa using HasValue.const q 0
    simp [(HasValue.const q c).value_eq,hz.value_eq]

theorem sheetValue_continuousAt {U : Type*} [TopologicalSpace U]
    (q : U → Fin 3 → ℂ) (s : U → ℂ) (x : U) {δ : F} (f : Cover δ)
    (hr : f.re ∈ regularAt (q x)) (hi : f.im ∈ regularAt (q x))
    (hq : ContinuousAt q x) (hs : ContinuousAt s x) :
    ContinuousAt (fun t => sheetValue (q t) (s t) f) x :=
  ((continuousAt_valueAt hr).comp hq).add (((continuousAt_valueAt hi).comp hq).mul hs)

/-- The pullback derivative on either signed branch, including the
derivative of the chosen root of the discriminant. -/
theorem sheetValue_derivative (q : ℝ → Fin 3 → ℂ) (dq : Fin 3 → ℂ) (s : ℝ → ℂ) (x : ℝ)
    {δ : F} (nz : δ ≠ 0) (hn : s x ≠ 0) (hd : HasValue (q x) δ ((s x)^2))
    (f : Cover δ) (hr : f.re ∈ regularAt (q x)) (hi : f.im ∈ regularAt (q x))
    (hq : ∀ j, HasDerivAt (fun t => q t j) (dq j) x)
    (hs : HasDerivAt s ((∑ j, valueAt (q x) (parameterDeriv j δ)*dq j)/(2*s x)) x) :
    HasDerivAt (fun t => sheetValue (q t) (s t) f)
      (∑ j, sheetValue (q x) (s x) (liftDeriv δ nz (parameterDeriv j) f)*dq j) x := by
  apply ((valueAt_derivative q dq x f.re hr hq).add
    ((valueAt_derivative q dq x f.im hi hq).mul hs)).congr_deriv
  have one : HasValue (q x) 1 1 := by simpa using HasValue.const (q x) 1
  have two : HasValue (q x) 2 2 := by simpa only [one_add_one_eq_two] using one.add one
  have he (j : Fin 3) :
      sheetValue (q x) (s x) (liftDeriv δ nz (parameterDeriv j) f) =
        valueAt (q x) (parameterDeriv j f.re) +
        (valueAt (q x) (parameterDeriv j f.im) +
         valueAt (q x) (parameterDeriv j δ)/(2*(s x)^2)*valueAt (q x) f.im)*s x := by
    have dd := valueAt_spec (regularAt_partial (show δ ∈ regularAt (q x) from ⟨_,hd⟩) j)
    have di := valueAt_spec (regularAt_partial hi j)
    have a := dd.div (two.mul hd) (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
    change _ + valueAt (q x) (parameterDeriv j f.im +
        parameterDeriv j δ/(2*δ)*f.im)*s x = _
    rw [(di.add (a.mul (valueAt_spec hi))).value_eq]
    rfl
  simp only [Fin.sum_univ_three,he]
  field_simp [hn]
  ring

end
end P10_A264947.QuadraticChart
