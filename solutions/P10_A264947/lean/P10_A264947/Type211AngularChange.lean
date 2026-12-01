import P10_A264947.Type211AngularCoordinates

namespace P10_A264947.Type211
open Matrix Finset

/-- Change from (dX,dz,dlog r) to (dX,dr,dlog(z/r)). -/
noncomputable def to31 (r z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![1,0,0;0,0,r;0,1/z,-1]

theorem to31_det (r z : ℂ) : (to31 r z).det = -r/z := by
  simp [to31,Matrix.det_fin_three]
  ring

noncomputable def angleMatrix31 (w : Fin 4 → ℂ) (u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  to31 (v/u) (1/u^4) * angleMatrix w u v

theorem angleMatrix31_det (w : Fin 4 → ℂ) (u v : ℂ) :
    (angleMatrix31 w u v).det = (-(v/u)/(1/u^4))*(angleMatrix w u v).det := by
  rw [angleMatrix31,Matrix.det_mul,to31_det]

theorem angleMatrix31_column (w : Fin 4 → ℂ) (u v : ℂ) (k : Fin 3) :
    let M := angleMatrix w u v
    (angleMatrix31 w u v)ᵀ k =
      ![M 0 k, (v/u)*M 2 k, M 1 k/(1/u^4)-M 2 k] := by
  ext i
  fin_cases i <;> simp [angleMatrix31,to31,Matrix.vecMul,dotProduct,Fin.sum_univ_three] <;> ring

end P10_A264947.Type211
