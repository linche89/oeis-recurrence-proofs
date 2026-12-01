import P10_A264947.Type4TorusTrace
import P10_A264947.TracedStokes

/-! The volume form of the actual integration torus in the type-4 spectral
coordinates X, y, log t. Columns are the three angular derivatives. -/
namespace P10_A264947.Type4
open RowSpectrum RegularSpectrum Type4Chart Finset Matrix
open MeasureTheory

noncomputable def angularFactor : ℂ := 2*Real.pi*Complex.I

noncomputable def physicalMatrix (w : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  of fun i k => ![e1Velocity k w, e2Velocity k w, e3Velocity k w] i

theorem physical_det (w : Fin 4 → ℂ) :
    (physicalMatrix w).det = angularFactor^3 * colorVand w := by
  let B : Matrix (Fin 3) (Fin 3) ℂ := !![w 0-w 3,w 1-w 3,w 2-w 3;
    (w 0-w 3)*(w 1+w 2),(w 1-w 3)*(w 0+w 2),(w 2-w 3)*(w 0+w 1);
    (w 0-w 3)*w 1*w 2,(w 1-w 3)*w 0*w 2,(w 2-w 3)*w 0*w 1]
  have h1 : e1 w = w 0+w 1+w 2+w 3 := rfl
  have freq : ∀ k : Fin 3, ∀ j : Fin 4, angleFrequency k j =
      if j=3 then -1 else if j.val=k.val then 1 else 0 := by decide
  have eq : physicalMatrix w = angularFactor • B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [physicalMatrix,B,angularFactor,e1Velocity,e2Velocity,e3Velocity,h1,e2,
        angleVelocity,freq,Fin.sum_univ_four]
      <;> ring
  rw [eq, det_smul, Fintype.card_fin, torus_jac_det]

noncomputable def rootSpeed (w : Fin 4 → ℂ) (u : ℂ) (k : Fin 3) : ℂ :=
  rootVelocity (e2 w) (e3 w) (e2Velocity k w) (e3Velocity k w) u

noncomputable def angleMatrix (w : Fin 4 → ℂ) (u : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  of fun i k =>
    let du := rootSpeed w u k
    ![(e1Velocity k w*u-e1 w*du)/u^2,
      (e3Velocity k w*u-3*e3 w*du)/u^4, -4*du/u] i

private theorem restore_tangent (a e f u da de df : ℂ)
    (hu : u ≠ 0) (h : u^4=e*u^2+2*f*u+3) (hd : 4*u^3-2*e*u-2*f ≠ 0) :
    let D := rootVelocity e f de df u
    let V := ![(da*u-a*D)/u^2,(df*u-3*f*D)/u^4,D]
    (jac (a/u) (f/u^3) u) *ᵥ V = ![da,de,df] := by
  let du := rootVelocity e f de df u
  have vel : du*(4*u^3-2*e*u-2*f) = de*u^2+2*df*u := div_mul_cancel₀ _ hd
  have eq : u*(4*u^3-2*e*u-2*f) = 2*u^4+2*f*u+6 := by linear_combination 2*h
  have middle : (2*u^4+2*f*u+6)*du = de*u^3+2*df*u^2 := by
    rw [← eq]
    linear_combination u*vel
  change jac (a/u) (f/u^3) u *ᵥ ![(da*u-a*du)/u^2,(df*u-3*f*du)/u^4,du] = _
  ext i
  fin_cases i <;> simp [jac,mulVec,dotProduct,Fin.sum_univ_three]
    <;> field_simp [hu] <;> first | ring1 | linear_combination middle

private theorem chart_det (w : Fin 4 → ℂ) (u : ℂ) (hu : u≠0)
    (hr : u^4=e2 w*u^2+2*e3 w*u+3) (hd : disc (e2 w) (e3 w) ≠ 0) :
    ((-u/4)*(jac (chartX w u) (chartY w u) u).det) * (angleMatrix w u).det =
      angularFactor^3 * colorVand w := by
  have den : 4*u^3-2*e2 w*u-2*e3 w ≠ 0 := by
    intro h
    exact hd ((bezout_root _ _ _ hr).symm.trans (by rw [h,mul_zero]))
  let scale : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1,1,-u/4]
  have col (k : Fin 3) : (scale * angleMatrix w u)ᵀ k =
      ![(e1Velocity k w*u-e1 w*rootSpeed w u k)/u^2,
        (e3Velocity k w*u-3*e3 w*rootSpeed w u k)/u^4,rootSpeed w u k] := by
    funext i
    fin_cases i <;> simp [scale,diagonal_mul,angleMatrix]
    <;> field_simp [hu]
  have mat : jac (chartX w u) (chartY w u) u * (scale * angleMatrix w u) = physicalMatrix w := by
    ext i k
    have h := congrFun (restore_tangent (e1 w) (e2 w) (e3 w) u
      (e1Velocity k w) (e2Velocity k w) (e3Velocity k w) hu hr den) i
    change ((jac (chartX w u) (chartY w u) u) *ᵥ ((scale * angleMatrix w u)ᵀ k)) i = _
    rw [col]
    exact h
  have h := congrArg Matrix.det mat
  rw [det_mul,det_mul,physical_det] at h
  have ds : scale.det = -u/4 := by simp [scale, det_diagonal,Fin.prod_univ_three]
  rw [ds] at h
  linear_combination h

/-- Normalized Mellin integrand before multiplying by the angular Jacobian. -/
noncomputable def ellipticWeight (w : Fin 4 → ℂ) (n : ℕ) (u : ℂ) : ℂ :=
  let x := chartX w u
  let y := chartY w u
  let t := chartT u
  let s := colorVand (fun j => w j/u)
  (((x+2-y-2*t)^4)/(2*(1+y+3*t))^3/s)/t^n

private theorem volume_weight (w l : Fin 4 → ℂ) (hi : Function.Injective l)
    (hw : e4 w=1) (hv : colorVand w ≠ 0) (hd : disc (e2 w) (e3 w) ≠ 0)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3) (i : Fin 4) (n : ℕ) :
    spectralWeight w n (l i) = (angleMatrix w (l i)).det * ellipticWeight w n (l i) /
      (4*angularFactor^3) := by
  let u := l i
  let U := (-u/4)*(jac (chartX w u) (chartY w u) u).det/colorVand w
  let d := (angleMatrix w u).det
  have hn : u ≠ 0 := by
    intro h
    have r := hr i
    change u^4=e2 w*u^2+2*e3 w*u+3 at r
    norm_num [h] at r
  have hr' : ∀ j, (l j)^4=e2 w*(l j)^2+2*e3 w*l j+3*e4 w := by
    simpa only [hw,mul_one] using hr
  have detrel : U*d = angularFactor^3 := by
    dsimp only [U,d]
    rw [div_mul_eq_mul_div, div_eq_iff hv]
    exact chart_det w u hn (hr i) hd
  have valrel : U*spectralWeight w n u = ellipticWeight w n u/4 := by
    have eq := weighted_summand w l hi hr' hw hd i n
    rw [amplitude_chart w l hi hr' hw hd i] at eq
    dsimp only [U,spectralWeight,ellipticWeight,u]
    convert eq using 1 <;> ring
  have hk : angularFactor ≠ 0 := by simp [angularFactor,Real.pi_ne_zero,Complex.I_ne_zero]
  change spectralWeight w n u = d*ellipticWeight w n u/(4*angularFactor^3)
  apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hk))).mpr
  rw [← detrel]
  linear_combination (4*d)*valrel

/-- The literal component equals the integral of the chart amplitude with its
signed angular Jacobian and the positive-index Mellin weight. -/
theorem component_angular (r : Fin 4 → ℂ) (hp : ∏ i, r i=1)
    (hreg : TorusComponents.IsRegular r) (hv : ∀ θ, colorVand (torusWeights r θ)≠0)
    (n : ℕ) : TorusComponents.component r 0 (n+1) =
      (1/24:ℂ) * ∫ θ : Phase, let w := torusWeights r θ
        rootTrace (e2 w,e3 w) (fun u => (angleMatrix w u).det * ellipticWeight w (n+1) u /
          (4*angularFactor^3)) ∂torusMeasure := by
  rw [component_rootTrace r hp hreg n]
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  let w := torusWeights r θ
  have hw : e4 w=1 := by simpa only [w,e4,Fin.prod_univ_four] using prod_torusWeights r hp θ
  have hd : disc (e2 w) (e3 w) ≠ 0 := hreg θ
  obtain ⟨l,hi,hr⟩ := exists_simple_roots _ _ hd
  change rootTrace (e2 w,e3 w) _ = rootTrace (e2 w,e3 w) _
  rw [rootTrace_eq _ l hi hr, rootTrace_eq _ l hi hr]
  exact sum_congr rfl fun i _ => volume_weight w l hi hw (hv θ) hd hr i (n+1)

end P10_A264947.Type4
