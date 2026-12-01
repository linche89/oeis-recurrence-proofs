import P10_A264947.Type22Angular

/-! The angular Jacobian of each actual type-22 sheet in the Mellin integral. -/
namespace P10_A264947.Type22Chart
open RowSpectrum RegularSpectrum TorusComponents Finset Matrix
noncomputable section

def turn : ℂ := 2*Real.pi*Complex.I

def colorTangents (w : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![fun k => e1Velocity k w, fun k => e2Velocity k w, fun k => e3Velocity k w]

theorem colorTangents_det (w : Fin 4 → ℂ) : (colorTangents w).det=turn^3*Type4Chart.colorVand w := by
  let A : Matrix (Fin 3) (Fin 3) ℂ :=
    !![w 0-w 3, w 1-w 3, w 2-w 3;
       (w 0-w 3)*(w 1+w 2), (w 1-w 3)*(w 0+w 2), (w 2-w 3)*(w 0+w 1);
       (w 0-w 3)*w 1*w 2, (w 1-w 3)*w 0*w 2, (w 2-w 3)*w 0*w 1]
  have e : e1 w=w 0+w 1+w 2+w 3 := rfl
  have front (k l : Fin 3) : angleVelocity k w l.castSucc =
      if l=k then turn*w l.castSucc else 0 := by
    unfold angleVelocity angleFrequency
    rw [Fin.snoc_castSucc]
    split_ifs <;> simp [turn]
  have v0 (k : Fin 3) : angleVelocity k w 0=if (0:Fin 3)=k then turn*w 0 else 0 := front k 0
  have v1 (k : Fin 3) : angleVelocity k w 1=if (1:Fin 3)=k then turn*w 1 else 0 := front k 1
  have v2 (k : Fin 3) : angleVelocity k w 2=if (2:Fin 3)=k then turn*w 2 else 0 := front k 2
  have v3 (k : Fin 3) : angleVelocity k w 3= -turn*w 3 := by
    change 2*Real.pi*Complex.I*((-1:ℤ):ℂ)*w 3=_
    simp [turn]
  have h : colorTangents w=turn • A := by
    ext i j
    fin_cases i <;> fin_cases j
    · change e1Velocity 0 w = turn*(w 0-w 3)
      simp +decide [e1Velocity,Fin.sum_univ_four,v0,v1,v2,v3]; ring
    · change e1Velocity 1 w = turn*(w 1-w 3)
      simp +decide [e1Velocity,Fin.sum_univ_four,v0,v1,v2,v3]; ring
    · change e1Velocity 2 w = turn*(w 2-w 3)
      simp +decide [e1Velocity,Fin.sum_univ_four,v0,v1,v2,v3]; ring
    · change e2Velocity 0 w = turn*((w 0-w 3)*(w 1+w 2))
      simp +decide [e2Velocity,Fin.sum_univ_four,v0,v1,v2,v3,e]; ring
    · change e2Velocity 1 w = turn*((w 1-w 3)*(w 0+w 2))
      simp +decide [e2Velocity,Fin.sum_univ_four,v0,v1,v2,v3,e]; ring
    · change e2Velocity 2 w = turn*((w 2-w 3)*(w 0+w 1))
      simp +decide [e2Velocity,Fin.sum_univ_four,v0,v1,v2,v3,e]; ring
    · change e3Velocity 0 w = turn*((w 0-w 3)*w 1*w 2)
      simp +decide [e3Velocity,Fin.sum_univ_four,v0,v1,v2,v3,e,e2];ring
    · change e3Velocity 1 w = turn*((w 1-w 3)*w 0*w 2)
      simp +decide [e3Velocity,Fin.sum_univ_four,v0,v1,v2,v3,e,e2];ring
    · change e3Velocity 2 w = turn*((w 2-w 3)*w 0*w 1)
      simp +decide [e3Velocity,Fin.sum_univ_four,v0,v1,v2,v3,e,e2];ring
  rw [h,det_smul]
  simp only [Fintype.card_fin,smul_eq_mul]
  exact congrArg (turn^3*·) (Type4Chart.torus_jac_det w)

def productDerivative (w : Fin 4 → ℂ) (p : ℂ) (k : Fin 3) :=
  pairVelocity (e2 w) (e3 w) (e2Velocity k w) (e3Velocity k w) p
def sumDerivative (w : Fin 4 → ℂ) (p : ℂ) (k : Fin 3) :=
  sumVelocity (e3 w) (e3Velocity k w) p (productDerivative w p k)

/-- Matrix of the actual angle derivatives of X,s,p. The entries are independent
of the order of the two roots. -/
def sheetTangents (w : Fin 4 → ℂ) (s p : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![fun k => (e1Velocity k w*s-e1 w*sumDerivative w p k)/s^2,
    fun k => sumDerivative w p k,fun k => productDerivative w p k]

private theorem inverse_tangents (s p a b : ℂ) (hp : p≠0) (hq : p^2+3≠0)
    (hH : H (Yc s p) (Tc p)≠0) :
    let c := pairVelocity (chartE s p) (chartF s p) a b p
    let d := sumVelocity (chartF s p) b p c
    2*s*d+(-1-3/p^2)*c=a ∧
      -(p+3/p)/2*d+(-s*(1-3/p^2)/2)*c=b := by
  dsimp only [pairVelocity,sumVelocity]
  rw [pairPartial_chart s p hp]
  unfold chartF
  constructor <;> field_simp [hp,hq,hH] <;> unfold H Yc Tc <;> field_simp [hp] <;> ring

theorem physical_times_sheet_of_coords (w : Fin 4 → ℂ) (s p : ℂ)
    (hs : s≠0) (hp : p≠0) (hh : p^2+3≠0) (hg : H (Yc s p) (Tc p)≠0)
    (he : e2 w=chartE s p) (hf : e3 w=chartF s p) :
    physicalJac (Xc (e1 w) s) s p * sheetTangents w s p = colorTangents w := by
  have ker (k : Fin 3) := inverse_tangents s p (e2Velocity k w) (e3Velocity k w) hp hh hg
  have mulrow (i j : Fin 3) : (physicalJac (Xc (e1 w) s) s p * sheetTangents w s p) i j =
      ∑ k, physicalJac (Xc (e1 w) s) s p i k * sheetTangents w s p k j := Matrix.mul_apply
  ext i j
  change (physicalJac (Xc (e1 w) s) s p * sheetTangents w s p) i j = colorTangents w i j
  rw [mulrow,Fin.sum_univ_three]
  fin_cases i
  · change s*((e1Velocity j w*s-e1 w*sumDerivative w p j)/s^2)+
      Xc (e1 w) s*sumDerivative w p j+0*productDerivative w p j=e1Velocity j w
    unfold Xc
    field_simp [hs];ring
  · change 0*_+2*s*sumDerivative w p j+(-1-3/p^2)*productDerivative w p j=e2Velocity j w
    simp only [zero_mul,zero_add,sumDerivative,productDerivative,he,hf]
    exact (ker j).1
  · change 0*_+(-(p+3/p)/2)*sumDerivative w p j+(-s*(1-3/p^2)/2)*productDerivative w p j=e3Velocity j w
    simp only [zero_mul,zero_add,sumDerivative,productDerivative,he,hf]
    exact (ker j).2

theorem physical_times_sheet (θ : Phase) (s p : ℂ) (h : IsBasePair θ s p) :
    let w := torusWeights baseRadii θ
    physicalJac (Xc (e1 w) s) s p * sheetTangents w s p = colorTangents w := by
  let w := torusWeights baseRadii θ
  obtain ⟨hs,hp,_,_⟩ := h.regular
  obtain ⟨u,v,hn,hu,hv,es,ep⟩ := h
  obtain ⟨he,hf⟩ := pair_coordinates hn hu hv
  rw [← es,← ep] at he hf
  change e2 w=chartE s p at he
  change e3 w=chartF s p at hf
  have hg := (base_pair_regular θ hn hu hv).2.2.2.1
  have hh := (product_resolvent (base_third_ne θ) hn hu hv).1
  change (u*v)^2+3≠0 at hh
  rw [← ep] at hh
  change H (Yc (u+v) (u*v)) (Tc (u*v))≠0 at hg
  rw [← es,← ep] at hg
  exact physical_times_sheet_of_coords w s p hs hp hh hg he hf

/-- Coefficient of dX∧dy∧dt/t pulled back to the three independent angle coordinates. -/
def angularDensity (w : Fin 4 → ℂ) (s p : ℂ) := (logJac s p * sheetTangents w s p).det

theorem pair_weight_of_jacobian (w : Fin 4 → ℂ) (s p : ℂ) (hp : p≠0)
    (hy : Yc s p-4≠0) (hH : H (Yc s p) (Tc p)≠0) (hvd : Type4Chart.colorVand w≠0)
    (hjac : physicalJac (Xc (e1 w) s) s p * sheetTangents w s p=colorTangents w) :
    let x := Xc (e1 w) s
    amp x (Yc s p) (Tc p)^2 * turn^3 =
      (1/8:ℂ)*(formNumerator x (Yc s p) (Tc p)/(Type4Chart.colorVand w/p^3))*angularDensity w s p := by
  let x := Xc (e1 w) s
  have hj := congrArg Matrix.det hjac
  change (physicalJac x s p * sheetTangents w s p).det=(colorTangents w).det at hj
  rw [Matrix.det_mul,colorTangents_det] at hj
  have eq := density x s p (Type4Chart.colorVand w) hp hvd hy hH
  let B := (sheetTangents w s p).det
  have hx : (physicalJac x s p).det * B / Type4Chart.colorVand w = turn^3 := by
    rw [show (physicalJac x s p).det*B=turn^3*Type4Chart.colorVand w from hj, mul_div_cancel_right₀ _ hvd]
  change amp x (Yc s p) (Tc p)^2*turn^3 = _ * _ * angularDensity w s p
  rw [← hx,angularDensity,Matrix.det_mul]
  change _ = _ * _ * ((logJac s p).det * B)
  linear_combination B*eq

/-- The original spectral amplitude with the complete Jacobian and all numerical
constants. This compares the actual angular density with the six-sheet Haar trace. -/
theorem pair_weight_pullback (θ : Phase) (s p : ℂ) (h : IsBasePair θ s p) :
    let w := torusWeights baseRadii θ
    let x := Xc (e1 w) s
    let y := Yc s p
    let t := Tc p
    amp x y t^2 * turn^3 =
      (1/8:ℂ)*(formNumerator x y t/(Type4Chart.colorVand w/p^3))*angularDensity w s p := by
  let w := torusWeights baseRadii θ
  have hj := physical_times_sheet θ s p h
  obtain ⟨_,hp,_,_⟩ := h.regular
  obtain ⟨u,v,hn,hu,hv,rfl,rfl⟩ := h
  have hfull := base_pair_regular θ hn hu hv
  exact pair_weight_of_jacobian w _ _ hp hfull.2.1 hfull.2.2.2.1 (base_vand_ne θ) hj

end
end P10_A264947.Type22Chart
