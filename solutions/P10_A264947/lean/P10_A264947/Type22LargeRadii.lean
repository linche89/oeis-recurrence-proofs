import P10_A264947.Type22PoleBounds

/-! The common large-radius construction for the other spectral components
also avoids all type-22 parameter poles. -/
namespace P10_A264947.Type22Chart
open RowSpectrum TorusComponents Finset
noncomputable section

/-- No particular proportions among the first three radii are needed for
the type-22 gap, once each is at least 100. -/
theorem pairGap_of_moduli (w : Fin 4 → ℂ) (hw : e4 w=1)
    (hm : ∀ i : Fin 3, (100:ℝ) ≤ ‖w i.castSucc‖) : PairGap (e2 w) (e3 w) := by
  let x := ‖w 0‖
  let y := ‖w 1‖
  let z := ‖w 2‖
  let u := ‖w 3‖
  let A := x*y*z
  have hx : 100≤x := hm 0
  have hy : 100≤y := hm 1
  have hz : 100≤z := hm 2
  have hu : 0≤u := norm_nonneg _
  have hp : x*y*z*u=1 := by
    have h := congrArg norm hw
    simpa only [e4,norm_mul,norm_one] using h
  have hA : (1000000:ℝ) ≤ A := by
    calc (1000000:ℝ) = 100*100*100 := by norm_num
         _ ≤ x*y*z := by gcongr
  have pair (v t : ℝ) (hv : 0≤v) (ht : 1≤t) (h : v*t=1) : v≤1 := by
    nlinarith only [mul_nonneg hv (sub_nonneg.mpr ht),h]
  have xyz (v t l : ℝ) (hv : 0≤v) (ht : 1≤t) (hl : 1≤l) (eq : v*t*l=1) : v≤1 := by
    apply pair v (t*l) hv (by nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hl),ht,hl])
    linear_combination eq
  have xy : x*y≤A := by dsimp [A]; nlinarith only [mul_nonneg (mul_nonneg (by linarith : 0≤x) (by linarith : 0≤y)) (show 0≤z-1 by linarith)]
  have xz : x*z≤A := by dsimp [A]; nlinarith only [mul_nonneg (mul_nonneg (by linarith : 0≤x) (by linarith : 0≤z)) (show 0≤y-1 by linarith)]
  have yz : y*z≤A := by dsimp [A]; nlinarith only [mul_nonneg (mul_nonneg (by linarith : 0≤y) (by linarith : 0≤z)) (show 0≤x-1 by linarith)]
  have xu : x*u≤1 := xyz (x*u) y z (mul_nonneg (by linarith) hu) (by linarith) (by linarith) (by linear_combination hp)
  have yu : y*u≤1 := xyz (y*u) x z (mul_nonneg (by linarith) hu) (by linarith) (by linarith) (by linear_combination hp)
  have zu : z*u≤1 := xyz (z*u) x y (mul_nonneg (by linarith) hu) (by linarith) (by linarith) (by linear_combination hp)
  have xyu : x*y*u≤1 := pair (x*y*u) z (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hu) (by linarith) (by linear_combination hp)
  have xzu : x*z*u≤1 := pair (x*z*u) y (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hu) (by linarith) (by linear_combination hp)
  have yzu : y*z*u≤1 := pair (y*z*u) x (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hu) (by linarith) (by linear_combination hp)
  have he : ‖e2 w‖ ≤ 3*A+3 := by
    unfold e2
    grw [norm_add_le,norm_add_le,norm_add_le,norm_add_le,norm_add_le]
    simp only [norm_mul]
    change x*y+x*z+x*u+y*z+y*u+z*u ≤ _
    linarith
  have hrest : ‖e3 w-w 0*w 1*w 2‖ ≤ 3 := by
    rw [show e3 w-w 0*w 1*w 2=w 0*w 1*w 3+w 0*w 2*w 3+w 1*w 2*w 3 by unfold e3;ring]
    grw [norm_add_le,norm_add_le]
    simp only [norm_mul]
    change x*y*u + x*z*u + y*z*u ≤ _
    linarith
  have lower := (abs_le.mp ((abs_norm_sub_norm_le (e3 w) (w 0*w 1*w 2)).trans hrest)).1
  simp only [norm_mul] at lower
  change -3≤ ‖e3 w‖-A at lower
  have fs : (A-3)^2 ≤ ‖e3 w‖^2 := by gcongr <;> linarith
  unfold PairGap
  nlinarith only [he,fs,hA,mul_nonneg (show 0≤A-1000000 by linarith) (show 0≤A by linarith)]

theorem pairGap_large_radii (r : Fin 4 → ℝ) (hpos : ∀ i,0<r i) (hprod : ∏ i,r i=1)
    (hmin : ∀ i : Fin 3,100≤r i.castSucc) (θ : Phase) :
    PairGap (e2 (torusWeights (fun i => (r i:ℂ)) θ)) (e3 (torusWeights (fun i => (r i:ℂ)) θ)) := by
  have hp : ∏ i,(r i:ℂ)=1 := by exact_mod_cast hprod
  apply pairGap_of_moduli
  · simpa only [e4,Fin.prod_univ_four] using prod_torusWeights _ hp θ
  · intro i
    have ch : ‖fourier 1 (θ i)‖=1 := by rw [fourier_apply]; exact Circle.norm_coe _
    simp only [torusWeights,Fin.snoc_castSucc,norm_mul,ch,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hpos i.castSucc)]
    exact hmin i

/-- The factors in G which disappear on the exceptional spectral locus are
also excluded by the same open gap in arbitrary normalized colors. -/
theorem gap_pair_regular {e f u v : ℂ} (hg : PairGap e f) (hd : RegularSpectrum.disc e f≠0)
    (hne : u≠v) (hu : u^4=e*u^2+2*f*u+3) (hv : v^4=e*v^2+2*f*v+3) :
    let s := u+v
    let p := u*v
    let y := Yc s p
    let t := Tc p
    s≠0 ∧ p≠0 ∧ y≠0 ∧ y-4≠0 ∧ y+12*t≠0 ∧ H y t≠0 ∧ Bp y t≠0 ∧ t≠0 ∧ t-1≠0 ∧ 9*t-1≠0 := by
  let s := u+v
  let p := u*v
  have nz {x : ℂ} (hx : x^4=e*x^2+2*f*x+3) : x≠0 := by rintro rfl; norm_num at hx
  have hp : p≠0 := mul_ne_zero (nz hu) (nz hv)
  have ⟨he,hf⟩ := pair_coordinates hne hu hv
  change e=chartE s p at he
  change f=chartF s p at hf
  have gap : 4*(‖e‖+2)<‖f‖^2 := by
    unfold PairGap at hg
    linarith [norm_nonneg e]
  have fn : f≠0 := by intro h;rw [h,norm_zero] at gap;linarith [norm_nonneg e]
  have sn : s ≠ 0 := by intro h;rw [hf] at fn;simp [chartF,h] at fn
  have ex : (f^2-4*e)^2-64 ≠ 0 := by
    intro h
    have hc : (f^2-4*e-8)*(f^2-4*e+8)=0 := by linear_combination h
    rcases mul_eq_zero.mp hc with ep|em
    · have eq : f^2=4*(e+2) := by linear_combination ep
      have val := congrArg norm eq
      norm_num only [norm_pow,norm_mul,Complex.norm_ofNat] at val
      linarith [norm_add_le e (2:ℂ),show ‖(2:ℂ)‖=2 by norm_num]
    · have eq : f^2=4*(e-2) := by linear_combination em
      have val := congrArg norm eq
      norm_num only [norm_pow,norm_mul,Complex.norm_ofNat] at val
      linarith [norm_sub_le e (2:ℂ),show ‖(2:ℂ)‖=2 by norm_num]
  rw [he,hf,spectral_discriminant s p hp] at hd
  rw [he,hf] at ex
  have crit : p^2*(p^2-1)*(p^2-9)*Bp (Yc s p) (Tc p) ≠ 0 := by
    rw [← exceptional_factor s p hp]
    exact mul_ne_zero (by norm_num) ex
  simp at hd crit
  refine ⟨sn,hp,div_ne_zero (pow_ne_zero _ sn) hp,hd.1.1.2,hd.1.2,hd.2,crit.2,
    div_ne_zero one_ne_zero (pow_ne_zero _ hp),?_,?_⟩
  · intro eq
    change 1/p^2-1=0 at eq
    field_simp [hp] at eq
    exact crit.1.1.2 (by linear_combination -eq)
  · intro eq
    change 9*(1/p^2)-1=0 at eq
    field_simp [hp] at eq
    exact crit.1.2 (by linear_combination -eq)

end
end P10_A264947.Type22Chart
