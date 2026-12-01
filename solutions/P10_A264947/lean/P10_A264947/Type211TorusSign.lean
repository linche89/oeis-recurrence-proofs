import P10_A264947.Type211TorusModes
import P10_A264947.Type211ColorDiscriminant

namespace P10_A264947.Type211
open RowSpectrum RegularSpectrum
noncomputable section

def signedRoot (w : Fin 4 → ℂ) (u v : ℂ) :=
  4*(v/u)^3*Type4Chart.colorVand (fun j => w j/u)

theorem signedRoot_sq (w : Fin 4 → ℂ) (u v : ℂ) (hw : e4 w=1) (hu : u≠0) (hv : v≠0)
    (huv : u≠v) (uRoot : u^4=e2 w*u^2+2*e3 w*u+3) (vRoot : v^4=e2 w*v^2+2*e3 w*v+3) :
    signedRoot w u v ^ 2 = discriminant (e1 w/u) (v/u) (1/u^4) := by
  let c (j : Fin 4) := w j/u
  let r := v/u
  let z := 1/u^4
  have hr : r≠0 := div_ne_zero hv hu
  obtain ⟨he,hf⟩ := two_root_coordinates hu hv huv uRoot vRoot
  have ca : c 0+c 1+c 2+c 3=e1 w/u := by change _=(w 0+w 1+w 2+w 3)/u; dsimp [c]; ring
  have ce : c 0*c 1+c 0*c 2+c 0*c 3+c 1*c 2+c 1*c 3+c 2*c 3=chartE r z := by
    have hh : e2 w=u^2*chartE r z := he
    unfold e2 at hh
    dsimp only [c]
    field_simp [hu]
    linear_combination hh
  have cf : c 0*c 1*c 2+c 0*c 1*c 3+c 0*c 2*c 3+c 1*c 2*c 3=chartF r z := by
    have hh : e3 w=u^3*chartF r z := hf
    unfold e3 at hh
    dsimp only [c]
    field_simp [hu]
    linear_combination hh
  have cz : c 0*c 1*c 2*c 3=z := by
    dsimp [c,z]
    field_simp [hu]
    exact hw
  have col := Type31.color_roots (c 0) (c 1) (c 2) (c 3)
  rw [ca,ce,cf,cz] at col
  rw [color_discriminant _ r z hr]
  change (4*r^3*Type4Chart.colorVand c)^2 = 16*r^6*_
  rw [col]
  dsimp only [Type4Chart.colorVand]
  ring

end
end P10_A264947.Type211
