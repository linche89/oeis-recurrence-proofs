import P10_A264947.Type211Chart
import P10_A264947.Type4Angular

namespace P10_A264947.Type211
open Matrix Finset RowSpectrum RegularSpectrum
noncomputable section

def er (r z : ℂ) := 1+2*r-3*z/r^2
def fr (r z : ℂ) := -(1+2*r-3*z/r^2)/2
def eScale (r z : ℂ) := 2*chartE r z-4*z*(3/r)
def fScale (r z : ℂ) := 3*chartF r z-4*z*(-3*(1+r)/(2*r))
def scalarJac (r z : ℂ) := eScale r z * fr r z - fScale r z * er r z

/-- The physical elementary coordinates as a differential in the rows
dX, dz, dlog r, including the sign from z = u⁻⁴. -/
def inverseMatrix (x r z u : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![u,-x*u/(4*z),0; 0,-u^2*eScale r z/(4*z),u^2*r*er r z;
    0,-u^3*fScale r z/(4*z),u^3*r*fr r z]

theorem inverseMatrix_det (x r z u : ℂ) :
    (inverseMatrix x r z u).det = -u^6*r*scalarJac r z/(4*z) := by
  simp [inverseMatrix,Matrix.det_fin_three,scalarJac]
  ring

theorem scalarJac_archived (r z : ℂ) (hr : r≠0) :
    scalarJac r z = chartAt r z 11/chartAt r z 12 := by
  have rows := jacobian_rows
  unfold chartAt
  rw [rows.1,rows.2]
  simp [scalarJac,eScale,fScale,er,fr,chartE,chartF,val]
  field_simp [hr]
  ring

theorem two_root_coordinates {E F u v : ℂ} (hu : u≠0) (hv : v≠0) (huv : u≠v)
    (h1 : u^4=E*u^2+2*F*u+3) (h2 : v^4=E*v^2+2*F*v+3) :
    E=u^2*chartE (v/u) (1/u^4) ∧ F=u^3*chartF (v/u) (1/u^4) := by
  have rr : v/u≠1 := fun h => huv ((div_eq_one_iff_eq hu).mp h).symm
  have eq := two_roots (v/u) (1/u^4) (E/u^2) (F/u^3) (div_ne_zero hv hu) rr
    (by field_simp [hu]; linear_combination h1)
    (by field_simp [hu]; linear_combination h2)
  constructor
  · rw [← eq.1]; field_simp
  · rw [← eq.2]; field_simp

/-- Simultaneous implicit differentiation at u and ru recovers both original
coefficient velocities. Their distinctness makes the two equations independent. -/
private theorem restore_coefficients (r z u du dv dE dF : ℂ)
    (hr : r≠0) (hr1 : r≠1) (hu : u≠0)
    (huv : du*(4*u^3-2*(u^2*chartE r z)*u-2*(u^3*chartF r z))=dE*u^2+2*dF*u)
    (hvv : dv*(4*(r*u)^3-2*(u^2*chartE r z)*(r*u)-2*(u^3*chartF r z))=
      dE*(r*u)^2+2*dF*(r*u)) :
    u*(eScale r z*du + er r z*(dv-r*du)) = dE ∧
      u^2*(fScale r z*du + fr r z*(dv-r*du)) = dF := by
  let A := u*(eScale r z*du+er r z*(dv-r*du))
  let B := u^2*(fScale r z*du+fr r z*(dv-r*du))
  have first : du*(4*u^3-2*(u^2*chartE r z)*u-2*(u^3*chartF r z))=A*u^2+2*B*u := by
    dsimp [A,B,eScale,fScale,er,fr,chartE,chartF]
    field_simp [hr]
    ring
  have other : dv*(4*(r*u)^3-2*(u^2*chartE r z)*(r*u)-2*(u^3*chartF r z))=
      A*(r*u)^2+2*B*(r*u) := by
    dsimp [A,B,eScale,fScale,er,fr,chartE,chartF]
    field_simp [hr]
    ring
  have zz : (A-dE)*(r*u^2*(r-1))=0 := by
    linear_combination (hvv-other)-r*(huv-first)
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_right
    (mul_ne_zero (mul_ne_zero hr (pow_ne_zero _ hu)) (sub_ne_zero.mpr hr1)))
  refine ⟨eq,?_⟩
  have zB : (B-dF)*(2*u)=0 := by rw [eq] at first; linear_combination huv-first
  exact sub_eq_zero.mp ((mul_eq_zero.mp zB).resolve_right (mul_ne_zero (by norm_num) hu))

def angleMatrix (w : Fin 4 → ℂ) (u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i k =>
    let r := v/u
    let z := 1/u^4
    let x := e1 w/u
    let du := Type4.rootSpeed w u k
    let dv := Type4.rootSpeed w v k
    ![(e1Velocity k w-x*du)/u, -4*z*du/u, (dv-r*du)/(r*u)] i

theorem matrix_restore (w : Fin 4 → ℂ) (u v : ℂ) (hu : u≠0) (hv : v≠0) (huv : u≠v)
    (rootU : u^4=e2 w*u^2+2*e3 w*u+3) (rootV : v^4=e2 w*v^2+2*e3 w*v+3)
    (hd : disc (e2 w) (e3 w)≠0) :
    inverseMatrix (e1 w/u) (v/u) (1/u^4) u * angleMatrix w u v = Type4.physicalMatrix w := by
  let r := v/u
  let z := 1/u^4
  have hr : r≠0 := div_ne_zero hv hu
  have hr1 : r≠1 := fun h => huv ((div_eq_one_iff_eq hu).mp h).symm
  have hz : z≠0 := div_ne_zero one_ne_zero (pow_ne_zero _ hu)
  have rv : r*u=v := div_mul_cancel₀ _ hu
  obtain ⟨hE,hF⟩ := two_root_coordinates hu hv huv rootU rootV
  have dn (t : ℂ) (h : t^4=e2 w*t^2+2*e3 w*t+3) : 4*t^3-2*e2 w*t-2*e3 w≠0 := by
    intro he
    exact hd ((bezout_root _ _ _ h).symm.trans (by rw [he,mul_zero]))
  have speed (t : ℂ) (ht : t^4=e2 w*t^2+2*e3 w*t+3) (k : Fin 3) :
      Type4.rootSpeed w t k*(4*t^3-2*e2 w*t-2*e3 w)=e2Velocity k w*t^2+2*e3Velocity k w*t :=
    div_mul_cancel₀ _ (dn t ht)
  ext i k
  let du := Type4.rootSpeed w u k
  let dv := Type4.rootSpeed w v k
  have restored := restore_coefficients r z u du dv (e2Velocity k w) (e3Velocity k w)
    hr hr1 hu (by rw [← hE,← hF]; exact speed u rootU k)
    (by rw [← hE,← hF,rv]; exact speed v rootV k)
  change ((inverseMatrix _ r z u) * angleMatrix w u v) i k = _
  fin_cases i
  · change (inverseMatrix _ r z u *ᵥ (angleMatrix w u v)ᵀ k) 0 = e1Velocity k w
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    change u*((e1Velocity k w-(e1 w/u)*du)/u)+(-(e1 w/u)*u/(4*z))*(-4*z*du/u)+0*_ = _
    field_simp [hu,hz]
    ring
  · change (inverseMatrix _ r z u *ᵥ (angleMatrix w u v)ᵀ k) 1 = e2Velocity k w
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    change 0*_+(-u^2*eScale r z/(4*z))*(-4*z*du/u)+(u^2*r*er r z)*((dv-r*du)/(r*u))=_
    rw [← restored.1]
    field_simp [hu,hz,hr]
    ring
  · change (inverseMatrix _ r z u *ᵥ (angleMatrix w u v)ᵀ k) 2 = e3Velocity k w
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    change 0*_+(-u^3*fScale r z/(4*z))*(-4*z*du/u)+(u^3*r*fr r z)*((dv-r*du)/(r*u))=_
    rw [← restored.2]
    field_simp [hu,hz,hr]
    ring

theorem angular_det (w : Fin 4 → ℂ) (u v : ℂ) (hu : u≠0) (hv : v≠0) (huv : u≠v)
    (rootU : u^4=e2 w*u^2+2*e3 w*u+3) (rootV : v^4=e2 w*v^2+2*e3 w*v+3)
    (hd : disc (e2 w) (e3 w)≠0) :
    (-u^6*(v/u)*scalarJac (v/u) (1/u^4)/(4*(1/u^4))) * (angleMatrix w u v).det =
      Type4.angularFactor^3 * Type4Chart.colorVand w := by
  have eq := congrArg Matrix.det (matrix_restore w u v hu hv huv rootU rootV hd)
  rw [Matrix.det_mul,inverseMatrix_det,Type4.physical_det] at eq
  exact eq

end
end P10_A264947.Type211
