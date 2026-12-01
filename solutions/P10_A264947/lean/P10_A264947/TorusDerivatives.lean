import P10_A264947.TorusStokes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Smooth lifts and derivatives of the actual color coordinates on the
three-dimensional integration torus. -/
namespace P10_A264947
open Finset RowSpectrum
open scoped Topology ContDiff
noncomputable section

/-- The three covering angles translated to a given base phase. -/
def phaseLift (θ : Phase) (x : Fin 3 → ℝ) : Phase := fun i => (x i : AddCircle (1:ℝ))+θ i

private theorem character_add (n : ℤ) (x y : AddCircle (1:ℝ)) :
    fourier n (x+y)=fourier n x*fourier n y := by
  rw [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  rfl

/-- All four color weights are smooth in the three real lifted angles. -/
theorem contDiff_weights_lift (r : Fin 4 → ℂ) (θ : Phase) (i : Fin 4) :
    ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => torusWeights r (phaseLift θ x) i) := by
  have coe (j : Fin 3) : ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => (x j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [torusWeights,Fin.snoc_last,phaseLift,character_add,fourier_coe_apply]
    fun_prop
  · simp only [torusWeights,Fin.snoc_castSucc,phaseLift,character_add,fourier_coe_apply]
    fun_prop

private lemma e1_expanded (w : Fin 4 → ℂ) : e1 w = w 0+w 1+w 2+w 3 := rfl

theorem contDiff_elementary_lift (r : Fin 4 → ℂ) (θ : Phase) :
    ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => e1 (torusWeights r (phaseLift θ x))) ∧
    ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => e2 (torusWeights r (phaseLift θ x))) ∧
    ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => e3 (torusWeights r (phaseLift θ x))) := by
  have h := contDiff_weights_lift r θ
  simp only [e1_expanded,e2,e3]
  constructor
  · fun_prop
  constructor <;> fun_prop

/-- The i-th angular parameter has weight +1 on color i, weight −1 on the last
color, and weight zero on the two remaining colors. -/
def angleFrequency (i : Fin 3) : Fin 4 → ℤ :=
  Fin.snoc (fun j => if j=i then 1 else 0) (-1)

def angleVelocity (i : Fin 3) (w : Fin 4 → ℂ) (j : Fin 4) : ℂ :=
  2*Real.pi*Complex.I*(angleFrequency i j : ℂ)*w j

theorem continuous_angle_path (θ : Phase) (i : Fin 3) :
    Continuous (fun u : ℝ => angleShift i u+θ) := by
  apply Continuous.add _ continuous_const
  apply continuous_pi
  intro j
  by_cases h : j=i
  · simpa [angleShift,h] using (AddCircle.continuous_mk' (1:ℝ))
  · simpa only [angleShift,if_neg h] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : AddCircle (1:ℝ))))

/-- Exact character identity on each one-parameter subgroup. -/
theorem weights_angle (r : Fin 4 → ℂ) (θ : Phase) (i : Fin 3) (j : Fin 4) (u : ℝ) :
    torusWeights r (angleShift i u+θ) j =
      fourier (angleFrequency i j) (u : AddCircle (1:ℝ))*torusWeights r θ j := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [torusWeights,angleFrequency,Fin.snoc_last,Pi.add_apply,character_add,prod_mul_distrib]
    have h : (∏ k, fourier (-1) (angleShift i u k)) = fourier (-1) (u : AddCircle (1:ℝ)) := by
      simp [angleShift,apply_ite (fourier (-1)),fourier_eval_zero,-fourier_apply]
    rw [h]
    ring
  · by_cases hk : k=i
    · subst k
      simp only [torusWeights,angleFrequency,Fin.snoc_castSucc,Pi.add_apply,angleShift,ite_true,character_add]
      ring
    · simp only [torusWeights,angleFrequency,Fin.snoc_castSucc,Pi.add_apply,angleShift,if_neg hk,
        zero_add,fourier_zero,one_mul]

/-- Angular velocity for the original torus specialization. -/
theorem hasDerivAt_weight_angle (r : Fin 4 → ℂ) (θ : Phase) (i : Fin 3) (j : Fin 4) (z : ℝ) :
    HasDerivAt (fun u : ℝ => torusWeights r (angleShift i u+θ) j)
      (angleVelocity i (torusWeights r (angleShift i z+θ)) j) z := by
  simp only [angleVelocity,weights_angle]
  have h := (hasDerivAt_fourier (1:ℝ) (angleFrequency i j) z).mul_const (torusWeights r θ j)
  apply h.congr_deriv
  push_cast
  ring

def e1Velocity (i : Fin 3) (w : Fin 4 → ℂ) := ∑ j, angleVelocity i w j
def e2Velocity (i : Fin 3) (w : Fin 4 → ℂ) := ∑ j, angleVelocity i w j*(e1 w-w j)
def e3Velocity (i : Fin 3) (w : Fin 4 → ℂ) :=
  ∑ j, angleVelocity i w j*(e2 w-w j*(e1 w-w j))

set_option backward.isDefEq.respectTransparency false in
/-- The first three elementary symmetric functions have explicit angular derivatives. -/
theorem hasDerivAt_elementary_angle (r : Fin 4 → ℂ) (θ : Phase) (i : Fin 3) (z : ℝ) :
    let w := fun u => torusWeights r (angleShift i u+θ)
    HasDerivAt (fun u => e1 (w u)) (e1Velocity i (w z)) z ∧
      HasDerivAt (fun u => e2 (w u)) (e2Velocity i (w z)) z ∧
      HasDerivAt (fun u => e3 (w u)) (e3Velocity i (w z)) z := by
  let w := fun u => torusWeights r (angleShift i u+θ)
  change HasDerivAt (fun u => e1 (w u)) (e1Velocity i (w z)) z ∧
    HasDerivAt (fun u => e2 (w u)) (e2Velocity i (w z)) z ∧
    HasDerivAt (fun u => e3 (w u)) (e3Velocity i (w z)) z
  have d (j : Fin 4) : HasDerivAt (fun u => w u j) (angleVelocity i (w z) j) z :=
    hasDerivAt_weight_angle r θ i j z
  have d2 (j k : Fin 4) := (d j).mul (d k)
  have d3 (j k m : Fin 4) := (d2 j k).mul (d m)
  refine ⟨?_,?_,?_⟩
  · exact (((d 0).add (d 1)).add (d 2)).add (d 3) |>.congr_deriv (by simp [e1Velocity,Fin.sum_univ_four])
  · apply (((((d2 0 1).add (d2 0 2)).add (d2 0 3)).add (d2 1 2)).add (d2 1 3) |>.add (d2 2 3)).congr_deriv
    simp only [e2Velocity,e1_expanded,Fin.sum_univ_four]
    ring
  · apply ((((d3 0 1 2).add (d3 0 1 3)).add (d3 0 2 3)).add (d3 1 2 3)).congr_deriv
    simp only [e3Velocity,e2,e1_expanded,Fin.sum_univ_four,Pi.mul_apply]
    ring

end
end P10_A264947
