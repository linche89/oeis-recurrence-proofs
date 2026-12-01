import P10_A264947.RationalCoordinates
import P10_A264947.RationalChainRule

/-! Evaluation of the rational change of coordinate derivations at regular
points. The same chain rule applies along each marked branch of the torus. -/
namespace P10_A264947.Type4.RationalChart
open Grid Type4Chart RowSpectrum CoordinateFrame Matrix Finset

noncomputable section

def axisAt : Fin 3 → Axis := ![.X,.y,.t]

theorem axisIndex_axisAt (j : Fin 3) : axisIndex (axisAt j) = j := by fin_cases j <;> rfl

theorem genericCoords_axisAt (j : Fin 3) : genericCoords (axisAt j) = colorCoordinates genericColors j := by
  fin_cases j <;> rfl

/-- Evaluate polynomial minors at a regular point by forming them in its
local ring. Inverting the determinant is the only additional requirement. -/
theorem inverse_matrix_values {q : Fin 3 → ℂ} {A : Matrix (Fin 3) (Fin 3) F}
    {B : Matrix (Fin 3) (Fin 3) ℂ} (h : ∀ i j, HasValue q (A i j) (B i j)) (hd : B.det ≠ 0)
    (i j : Fin 3) : HasValue q (A⁻¹ i j) (B⁻¹ i j) := by
  let L : Matrix (Fin 3) (Fin 3) (regularAt q) := fun i j => ⟨A i j, B i j, h i j⟩
  let ι := (regularAt q).val.toRingHom
  let ev := (evaluation q).toRingHom
  have hi : ι.mapMatrix L = A := rfl
  have he : ev.mapMatrix L = B := by
    ext k l
    exact (h k l).value_eq
  have valL (z : regularAt q) : HasValue q (ι z) (ev z) := valueAt_spec z.property
  have detL := valL L.det
  rw [ι.map_det, ev.map_det, hi, he] at detL
  have cof := valL (L.adjugate i j)
  change HasValue q (ι.mapMatrix L.adjugate i j) (ev.mapMatrix L.adjugate i j) at cof
  rw [ι.map_adjugate, ev.map_adjugate,hi,he] at cof
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  exact (detL.inv hd).mul cof

theorem marked_matrix_values (q : Fin 3 → ℂ) (z : Fin 4 → ℂ)
    (hc : ∀ i, HasValue q (genericColors i) (z i)) (i j : Fin 3) :
    HasValue q (jacobian parameterDeriv (colorCoordinates genericColors) i j) (markedJacobian z i j) := by
  let L (i : Fin 4) : regularAt q := ⟨genericColors i, z i, hc i⟩
  let ι := (regularAt q).val.toRingHom
  let ev := (evaluation q).toRingHom
  have hev : (fun k => ev (L k)) = z := funext fun k => (hc k).value_eq
  have he := valueAt_spec (markedJacobian L i j).property
  change HasValue q (ι.mapMatrix (markedJacobian L) i j) (ev.mapMatrix (markedJacobian L) i j) at he
  rw [map_markedJacobian, map_markedJacobian,hev] at he
  rw [generic_parameter_jacobian]
  exact he

/-- Coefficients of the actual coordinate derivatives specialize to the
inverse of the numeric marked-point Jacobian. -/
theorem chart_inverse_values (q : Fin 3 → ℂ) (z : Fin 4 → ℂ)
    (hc : ∀ i, HasValue q (genericColors i) (z i)) (hd : (markedJacobian z).det ≠ 0)
    (a i : Fin 3) : HasValue q ((jacobian parameterDeriv (colorCoordinates genericColors))⁻¹ a i)
      ((markedJacobian z)⁻¹ a i) :=
  inverse_matrix_values (marked_matrix_values q z hc) hd a i

private theorem sum_values {q : Fin 3 → ℂ} {ι : Type*} (I : Finset ι) (f : ι → F)
    (g : ι → ℂ) (h : ∀ i∈I, HasValue q (f i) (g i)) : HasValue q (∑ i∈I, f i) (∑ i∈I, g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using HasValue.const q 0
  | insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem chartDeriv_value (q : Fin 3 → ℂ) (z : Fin 4 → ℂ)
    (hc : ∀ i, HasValue q (genericColors i) (z i)) (hd : (markedJacobian z).det ≠ 0)
    (a : Axis) (f : F) (hf : f ∈ regularAt q) :
    HasValue q (chartDeriv a f) (∑ i, (markedJacobian z)⁻¹ (axisIndex a) i * valueAt q (parameterDeriv i f)) := by
  let M := (jacobian parameterDeriv (colorCoordinates genericColors))⁻¹
  have formula : chartDeriv a f = ∑ i : Fin 3, M (axisIndex a) i * parameterDeriv i f := by
    change (∑ i : Fin 3, M (axisIndex a) i • parameterDeriv i) f = _
    simp [Fin.sum_univ_three, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  rw [formula]
  exact sum_values univ _ _ fun i _ => (chart_inverse_values q z hc hd (axisIndex a) i).mul
    (valueAt_spec (regularAt_partial hf i))

theorem parameter_expansion (i : Fin 3) (f : F) :
    parameterDeriv i f = ∑ j : Fin 3, parameterDeriv i (genericCoords (axisAt j)) * chartDeriv (axisAt j) f := by
  have he := coordinate_decomposition parameterDeriv param (colorCoordinates genericColors) partial_param
    (fun _ _ h => derivation_ext h) generic_jacobian_ne (parameterDeriv i) f
  simpa only [genericCoords_axisAt, chartDeriv, axisIndex_axisAt] using he

/-- Directional derivative along an actual curve, expressed in its three
chart-coordinate velocities. A separate angle formula can supply those velocities. -/
theorem chart_curve_derivative (q : ℝ → Fin 3 → ℂ) (dq vel : Fin 3 → ℂ) (x : ℝ) (f : F)
    (hf : f ∈ regularAt (q x)) (hcoord : ∀ a, genericCoords a ∈ regularAt (q x))
    (hgrad : ∀ a, chartDeriv a f ∈ regularAt (q x))
    (hq : ∀ j, HasDerivAt (fun t => q t j) (dq j) x)
    (hv : ∀ j, HasDerivAt (fun t => valueAt (q t) (genericCoords (axisAt j))) (vel j) x) :
    HasDerivAt (fun t => valueAt (q t) f) (∑ j, valueAt (q x) (chartDeriv (axisAt j) f)*vel j) x := by
  have vel_eq (j : Fin 3) : vel j = ∑ i, valueAt (q x) (parameterDeriv i (genericCoords (axisAt j)))*dq i :=
    (hv j).unique (valueAt_derivative q dq x _ (hcoord _) hq)
  have deriv_eq (i : Fin 3) : valueAt (q x) (parameterDeriv i f) =
      ∑ j : Fin 3, valueAt (q x) (parameterDeriv i (genericCoords (axisAt j))) *
        valueAt (q x) (chartDeriv (axisAt j) f) := by
    rw [parameter_expansion i f]
    exact (sum_values univ _ _ fun j _ => (valueAt_spec (regularAt_partial (hcoord _) i)).mul
      (valueAt_spec (hgrad (axisAt j)))).value_eq
  convert valueAt_derivative q dq x f hf hq using 1
  simp_rw [vel_eq, deriv_eq, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- The third component is the logarithmic derivative used by the torus chart. -/
def logGradient (f : F) : Fin 3 → F :=
  ![chartDeriv .X f, chartDeriv .y f, genericCoords .t * chartDeriv .t f]

theorem chart_curve_log_derivative (q : ℝ → Fin 3 → ℂ) (dq speed : Fin 3 → ℂ)
    (x : ℝ) (f : F) (T : ℂ) (ht : HasValue (q x) (genericCoords .t) T)
    (hf : f ∈ regularAt (q x)) (hcoord : ∀ a, genericCoords a ∈ regularAt (q x))
    (hgrad : ∀ a, chartDeriv a f ∈ regularAt (q x))
    (hq : ∀ j, HasDerivAt (fun t => q t j) (dq j) x)
    (hv : ∀ j, HasDerivAt (fun t => valueAt (q t) (genericCoords (axisAt j)))
      (![speed 0,speed 1,T*speed 2] j) x) :
    HasDerivAt (fun t => valueAt (q t) f) (∑ j, valueAt (q x) (logGradient f j)*speed j) x := by
  have he := chart_curve_derivative q dq ![speed 0,speed 1,T*speed 2] x f hf hcoord hgrad hq hv
  have hp := (ht.mul (valueAt_spec (hgrad .t))).value_eq
  convert he using 1
  simp [Fin.sum_univ_three,logGradient,axisAt,hp]
  ring

end
end P10_A264947.Type4.RationalChart
