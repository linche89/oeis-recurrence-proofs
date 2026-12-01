import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Derivation.Lie

/-! An invertible coordinate Jacobian converts the partial derivations of
a rational function field to the commuting coordinate derivations of the chart. -/
namespace P10_A264947.Type4.CoordinateFrame
open Finset Matrix
open scoped Matrix

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

private def atPoint (f : F) : Derivation K F F →+ F where
  toFun D := D f
  map_zero' := rfl
  map_add' _ _ := rfl

private def combination (p : Fin n → Derivation K F F) (w : Fin n → F) : Derivation K F F :=
  ∑ i, w i • p i

private theorem combination_apply (p : Fin n → Derivation K F F) (w : Fin n → F) (f : F) :
    combination p w f = ∑ i, w i*p i f := by
  have he := map_sum (atPoint (K := K) f) (fun i => w i • p i) univ
  exact he

/-- The row index is the parameter partial, and the column index is the new coordinate. -/
def jacobian (p : Fin n → Derivation K F F) (v : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  fun i j => p i (v j)

noncomputable def coordinate (p : Fin n → Derivation K F F) (v : Fin n → F)
    (a : Fin n) : Derivation K F F := combination p ((jacobian p v)⁻¹ a)

/-- The inverse-Jacobian derivation has its prescribed Kronecker values. -/
theorem coordinate_apply (p : Fin n → Derivation K F F) (v : Fin n → F)
    (hj : (jacobian p v).det ≠ 0) (a i : Fin n) :
    coordinate p v a (v i) = if i=a then 1 else 0 := by
  rw [coordinate, combination_apply]
  have he := congrFun (congrFun (Matrix.nonsing_inv_mul (jacobian p v) (isUnit_iff_ne_zero.mpr hj)) a) i
  simpa only [Matrix.mul_apply, Matrix.one_apply, jacobian, eq_comm] using he

/-- If the parameter values determine a derivation, any nonsingular chart also
determines it. This holds even if the chart coordinates generate a proper subfield. -/
theorem ext_on_coordinates (p : Fin n → Derivation K F F) (h v : Fin n → F)
    (hp : ∀ i j, p i (h j) = if j=i then 1 else 0)
    (hex : ∀ D E : Derivation K F F, (∀ i, D (h i) = E (h i)) → D=E)
    (hj : (jacobian p v).det ≠ 0) (D E : Derivation K F F)
    (hv : ∀ i, D (v i) = E (v i)) : D=E := by
  have expansion (d : Derivation K F F) : d = combination p (fun j => d (h j)) := by
    apply hex
    intro i
    rw [combination_apply]
    simp [hp, mul_ite]
  have values (d : Derivation K F F) :
      (fun i => d (v i)) = (fun j => d (h j)) ᵥ* jacobian p v := by
    funext i
    conv_lhs => rw [expansion d, combination_apply]
    rfl
  have he := congrArg (fun w : Fin n → F => w ᵥ* (jacobian p v)⁻¹) (funext hv)
  rw [values D, values E, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hj), Matrix.vecMul_one, Matrix.vecMul_one] at he
  exact hex D E (congrFun he)

/-- Expand any field derivation in the inverse-Jacobian coordinate basis. -/
theorem coordinate_decomposition (p : Fin n → Derivation K F F) (h v : Fin n → F)
    (hp : ∀ i j, p i (h j) = if j=i then 1 else 0)
    (hex : ∀ D E : Derivation K F F, (∀ i, D (h i) = E (h i)) → D=E)
    (hj : (jacobian p v).det ≠ 0) (D : Derivation K F F) (f : F) :
    D f = ∑ i, D (v i) * coordinate p v i f := by
  have he : D = combination (coordinate p v) (fun i => D (v i)) := by
    apply ext_on_coordinates p h v hp hex hj
    intro j
    rw [combination_apply]
    simp [coordinate_apply p v hj, mul_ite]
  calc
    D f = combination (coordinate p v) (fun i => D (v i)) f := congrArg (fun d : Derivation K F F => d f) he
    _ = _ := combination_apply _ _ _

/-- Mixed derivatives commute because the Lie bracket is a derivation and
annihilates every nonsingular chart coordinate. -/
theorem coordinates_commute (p : Fin n → Derivation K F F) (h v : Fin n → F)
    (hp : ∀ i j, p i (h j) = if j=i then 1 else 0)
    (hex : ∀ D E : Derivation K F F, (∀ i, D (h i) = E (h i)) → D=E)
    (hj : (jacobian p v).det ≠ 0) (a b : Fin n) :
    Function.Commute (coordinate p v a) (coordinate p v b) := by
  have hz : ⁅coordinate p v a, coordinate p v b⁆ = 0 := by
    apply ext_on_coordinates p h v hp hex hj
    intro i
    rw [Derivation.commutator_apply, coordinate_apply _ _ hj, coordinate_apply _ _ hj]
    split_ifs <;> simp
  intro f
  have he := congrArg (fun d : Derivation K F F => d f) hz
  exact sub_eq_zero.mp he

end P10_A264947.Type4.CoordinateFrame
