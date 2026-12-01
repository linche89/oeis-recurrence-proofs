import P10_A264947.Type211Weights

/-! The two distinguished spectral roots are 1 and r after rescaling. This
determines the chart parameters and its full Jacobian. -/
namespace P10_A264947.Type211

attribute [local simp] deriv_numeral

variable {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]

def chartE (r z : R) := 1+r+r^2+3*z/r

def chartF (r z : R) := -(1+r)*(r+3*z/r)/2

omit [Algebra ℚ R] in
/-- The two root equations of s⁴-e s²-2f s-3z determine e and f
on the regular chart, where the doubled and omitted roots differ. -/
theorem two_roots (r z e f : R) (hr : r ≠ 0) (hr1 : r ≠ 1)
    (h1 : 1=e+2*f+3*z) (h2 : r^4=e*r^2+2*f*r+3*z) :
    e=chartE r z ∧ f=chartF r z := by
  have eq : (r-1)*(e*r-(r^3+r^2+r+3*z))=0 := by
    linear_combination -h2 + r*h1
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hr1))
  constructor
  · unfold chartE
    field_simp [hr]
    linear_combination hh
  · unfold chartF
    field_simp [hr]
    linear_combination -r*h1-hh

private theorem chart_data :
    coefficientRow 11 = [(-2,0,3),(-3,0,4),(3,0,5),(2,0,6),(6,1,1),(-6,1,4),(-9,2,0),(9,2,1)] ∧
    coefficientRow 12 = [(2,0,3)] ∧
    coefficientRow 15 = [(4,0,1),(1,0,2),(1,0,3),(3,1,0),(-1,1,1)] ∧
    coefficientRow 16 = [(2,0,1)] ∧
    coefficientRow 17 = [(4,0,1),(-2,0,2),(-2,0,3),(-6,1,0),(6,1,1)] ∧
    coefficientRow 18 = [(-1,0,2),(-1,0,3),(-4,0,4),(1,1,0),(-3,1,1)] ∧
    coefficientRow 19 = [(-2,0,3)] ∧
    coefficientRow 20 = [(2,0,2),(2,0,3),(-4,0,4),(-6,1,0),(6,1,1)] := by
  native_decide

/-- Rows 11 and 12 of the same archival check used throughout this chart. -/
theorem jacobian_rows : coefficientRow 11 =
    [(-2,0,3),(-3,0,4),(3,0,5),(2,0,6),(6,1,1),(-6,1,4),(-9,2,0),(9,2,1)] ∧
    coefficientRow 12=[(2,0,3)] := ⟨chart_data.1,chart_data.2.1⟩

/-- Normalized determinant (2e−4ze_z)f_r − (3f−4zf_z)e_r; its sign and
its r-dependent factor agree with the rational function in the certificate. -/
theorem jacobian (r z : R) (Dr Dz : Derivation ℚ R R) (hrr : Dr r=1) (hrz : Dr z=0)
    (hzr : Dz r=0) (hzz : Dz z=1) (hr : r ≠ 0) :
    (2*chartE r z-4*z*Dz (chartE r z))*Dr (chartF r z)
      -(3*chartF r z-4*z*Dz (chartF r z))*Dr (chartE r z) =
    chartAt r z 11/chartAt r z 12 := by
  obtain ⟨j,jd,_⟩ := chart_data
  simp [chartE,chartF,chartAt,j,jd,val,Derivation.leibniz,Derivation.leibniz_div,
    Derivation.leibniz_pow,smul_eq_mul,hrr,hrz,hzr,hzz]
  field_simp [hr]
  ring

omit [Algebra ℚ R] in
/-- The archived linear-in-X b₁ and bᵣ agree with the partial-fraction
amplitudes of the normalized quartic, after clearing the pole factors. -/
theorem mode_weights (x r z : R) (hr : r≠0) :
    (chartAt r z 15+x*chartAt r z 16)*(4-2*chartE r z-2*chartF r z) =
        (x+2*chartE r z+3*chartF r z+4*z)*chartAt r z 17 ∧
    (chartAt r z 18+x*chartAt r z 19)*(4*r^3-2*chartE r z*r-2*chartF r z) =
        (x*r^2+2*chartE r z*r+3*chartF r z+4*z/r)*chartAt r z 20 := by
  obtain ⟨_,_,b10,b11,b1d,br0,br1,brd⟩ := chart_data
  constructor <;>
    simp [chartAt,val,b10,b11,b1d,br0,br1,brd,chartE,chartF] <;>
    field_simp [hr] <;> ring

end P10_A264947.Type211
