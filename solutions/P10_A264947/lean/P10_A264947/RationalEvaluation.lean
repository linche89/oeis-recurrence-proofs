import P10_A264947.RationalPartials
import Mathlib.Topology.Algebra.MvPolynomial

/-! Specialize a rational function only where some polynomial denominator
is nonzero. The resulting local subalgebra has a genuine evaluation map. -/
namespace P10_A264947.Type4.RationalChart
open MvPolynomial

noncomputable section
open Classical

def HasValue (q : Fin 3 → ℂ) (f : F) (z : ℂ) : Prop :=
  ∃ a b : R, aeval q b ≠ 0 ∧ f * algebraMap R F b = algebraMap R F a ∧ z * aeval q b = aeval q a

theorem polynomial_value (q : Fin 3 → ℂ) (a : R) :
    HasValue q (algebraMap R F a) (aeval q a) := by
  exact ⟨a,1,by simp,by simp,by simp⟩

theorem param_value (q : Fin 3 → ℂ) (i : Fin 3) : HasValue q (param i) (q i) := by
  simpa only [param,aeval_X] using polynomial_value q (X i)

namespace HasValue
variable {q : Fin 3 → ℂ} {f g : F} {x y : ℂ}

theorem unique (h : HasValue q f x) (h' : HasValue q f y) : x=y := by
  obtain ⟨a,b,hb,ab,ab'⟩ := h
  obtain ⟨c,d,hd,cd,cd'⟩ := h'
  have eq : a*d=c*b := by
    apply IsFractionRing.injective R F
    simp only [map_mul,← ab,← cd]
    ring
  have he := congrArg (aeval q) eq
  simp only [map_mul,← ab',← cd'] at he
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  linear_combination he

theorem add (h : HasValue q f x) (h' : HasValue q g y) : HasValue q (f+g) (x+y) := by
  obtain ⟨a,b,hb,ab,ab'⟩ := h
  obtain ⟨c,d,hd,cd,cd'⟩ := h'
  refine ⟨a*d+c*b,b*d,by simpa using mul_ne_zero hb hd,?_,?_⟩
  · simp only [map_add,map_mul,← ab,← cd]
    ring
  · simp only [map_add,map_mul,← ab',← cd']
    ring

theorem mul (h : HasValue q f x) (h' : HasValue q g y) : HasValue q (f*g) (x*y) := by
  obtain ⟨a,b,hb,ab,ab'⟩ := h
  obtain ⟨c,d,hd,cd,cd'⟩ := h'
  refine ⟨a*c,b*d,by simpa using mul_ne_zero hb hd,?_,?_⟩
  · simp only [map_mul,← ab,← cd]
    ring
  · simp only [map_mul,← ab',← cd']
    ring

theorem neg (h : HasValue q f x) : HasValue q (-f) (-x) := by
  obtain ⟨a,b,hb,ab,ab'⟩ := h
  exact ⟨-a,b,hb,by simp only [neg_mul,map_neg,ab],by simp only [neg_mul,map_neg,ab']⟩

theorem sub (h : HasValue q f x) (h' : HasValue q g y) : HasValue q (f-g) (x-y) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem const (q : Fin 3 → ℂ) (c : ℂ) : HasValue q (algebraMap ℂ F c) c := by
  have he : algebraMap R F (C c) = algebraMap ℂ F c :=
    (IsScalarTower.algebraMap_apply ℂ R F c).symm
  simpa only [he,aeval_C,Algebra.algebraMap_self_apply] using polynomial_value q (C c)

theorem ne_zero (h : HasValue q f x) (hx : x ≠ 0) : f ≠ 0 := by
  intro same
  have hz : HasValue q (0 : F) (0:ℂ) := by simpa using const q 0
  exact hx ((same ▸ h : HasValue q 0 x).unique hz)

theorem inv (h : HasValue q f x) (hx : x≠0) : HasValue q f⁻¹ x⁻¹ := by
  have hf := h.ne_zero hx
  obtain ⟨a,b,hb,ab,ab'⟩ := h
  refine ⟨b,a,by rw [← ab']; exact mul_ne_zero hx hb,?_,?_⟩
  · rw [← ab,← mul_assoc, inv_mul_cancel₀ hf, one_mul]
  · rw [← ab',← mul_assoc, inv_mul_cancel₀ hx, one_mul]

theorem div (h : HasValue q f x) (h' : HasValue q g y) (hy : y≠0) : HasValue q (f/g) (x/y) := by
  simpa only [div_eq_mul_inv] using h.mul (h'.inv hy)
end HasValue

def regularAt (q : Fin 3 → ℂ) : Subalgebra ℂ F where
  carrier := {f | ∃ z, HasValue q f z}
  algebraMap_mem' c := ⟨c,HasValue.const q c⟩
  zero_mem' := ⟨0,by simpa using HasValue.const q 0⟩
  one_mem' := ⟨1,by simpa using HasValue.const q 1⟩
  add_mem' := by rintro f g ⟨x,hx⟩ ⟨y,hy⟩; exact ⟨_,hx.add hy⟩
  mul_mem' := by rintro f g ⟨x,hx⟩ ⟨y,hy⟩; exact ⟨_,hx.mul hy⟩

def valueAt (q : Fin 3 → ℂ) (f : F) := if h : f ∈ regularAt q then h.choose else 0

theorem HasValue.value_eq {q : Fin 3 → ℂ} {f : F} {z : ℂ} (hz : HasValue q f z) :
    valueAt q f = z := by
  have h : f ∈ regularAt q := ⟨z,hz⟩
  rw [valueAt,dif_pos h]
  exact HasValue.unique h.choose_spec hz

theorem valueAt_spec {q : Fin 3 → ℂ} {f : F} (h : f ∈ regularAt q) : HasValue q f (valueAt q f) := by
  obtain ⟨z,hz⟩ := h
  rwa [hz.value_eq]

/-- The fixed-point evaluation homomorphism is defined on the local algebra
of regular functions. -/
def evaluation (q : Fin 3 → ℂ) : regularAt q →ₐ[ℂ] ℂ where
  toFun f := valueAt q f.val
  map_zero' := by simpa using (HasValue.const q 0).value_eq
  map_one' := by simpa using (HasValue.const q 1).value_eq
  map_add' f g := ((valueAt_spec f.property).add (valueAt_spec g.property)).value_eq
  map_mul' f g := ((valueAt_spec f.property).mul (valueAt_spec g.property)).value_eq
  commutes' z := (HasValue.const q z).value_eq

theorem continuousAt_valueAt {q₀ : Fin 3 → ℂ} {f : F} (h : f ∈ regularAt q₀) :
    ContinuousAt (fun q => valueAt q f) q₀ := by
  obtain ⟨_,a,b,hb,he,_⟩ := h
  have hcont (p : R) : Continuous (fun q : Fin 3 → ℂ => aeval q p) := by
    simpa only [aeval_eq_eval] using p.continuous_eval
  apply ((hcont a).continuousAt.div (hcont b).continuousAt hb).congr
  filter_upwards [(hcont b).continuousAt.tendsto.eventually_ne hb] with q hq
  exact (HasValue.value_eq (f := f) (z := aeval q a / aeval q b)
    ⟨a,b,hq,he,div_mul_cancel₀ _ hq⟩).symm

end
end P10_A264947.Type4.RationalChart
