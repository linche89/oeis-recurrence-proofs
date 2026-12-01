import P10_A264947.Type211TorusSign
import P10_A264947.Type211TorusRegular

namespace P10_A264947.Type211
open RowSpectrum RegularSpectrum Finset MeasureTheory
noncomputable section

/-- The normalized two-form amplitude H/sqrt(D), including the Mellin
factor for t = −v/(3u). -/
def mellinWeight (w : Fin 4 → ℂ) (n : ℕ) (u v : ℂ) :=
  let r := v/u
  amplitude (e1 w/u) r (1/u^4) / signedRoot w u v / (-r/3)^n

theorem marked_volume (w : Fin 4 → ℂ) (u v : ℂ) (hw : e4 w=1)
    (hd : disc (e2 w) (e3 w)≠0) (hvand : Type4Chart.colorVand w≠0) (ne : u≠v)
    (rootU : u^4=e2 w*u^2+2*e3 w*u+3) (rootV : v^4=e2 w*v^2+2*e3 w*v+3) (n : ℕ) :
    12*markedWeight w n u v = (angleMatrix w u v).det * mellinWeight w n u v / Type4.angularFactor^3 := by
  let x := e1 w/u
  let r := v/u
  let z := 1/u^4
  let s := Type4Chart.colorVand (fun k => w k/u)
  let P := chartAt r z 13/chartAt r z 14
  let K := Type4.angularFactor
  let D := (angleMatrix w u v).det
  let b := rawMode w u
  let c := rawMode w v
  let t := -r/3
  have hu : u≠0 := by intro he; norm_num [he] at rootU
  have hv : v≠0 := by intro he; norm_num [he] at rootV
  obtain ⟨hr,hz,p10,p12,p13,p14,p17,p18,p20⟩ := amplitude_poles w u v hw hd hvand ne rootU rootV
  change r≠0 at hr
  change z≠0 at hz
  have hs : s≠0 := by
    have eq := Type4Chart.vand_normalize w u hu
    change Type4Chart.colorVand w = u^6*s at eq
    exact right_ne_zero_of_mul (eq ▸ hvand)
  have hk : K≠0 := by simp [K,Type4.angularFactor,Real.pi_ne_zero,Complex.I_ne_zero]
  have hp : P≠0 := div_ne_zero p13 p14
  obtain ⟨m1,m2⟩ := markedModes w u v hw hu hv ne hd rootU rootV p17 p20
  have nc : c≠0 := rawMode_ne_zero w hw hd hvand v rootV
  have dd : discriminant x r z / (16*r^6) = s^2 := by
    have sq := signedRoot_sq w u v hw hu hv ne rootU rootV
    change (4*r^3*s)^2 = discriminant x r z at sq
    rw [← sq]
    apply (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 6 hr))).mpr
    ring
  have H : amplitude x r z = 4*r^3*(r*scalarJac r z*s^2*b/(z*P*c)) := by
    rw [← normalized_spectral_weight x r z hr hz p10 p12 p13 p14 p17 p18 p20]
    unfold normalizedSpectralWeight
    dsimp only
    rw [← scalarJac_archived r z hr,dd,← m1,← m2]
  have pm : productMode w = -s^2/(3*P) := by
    have ep : P=disc (e2 w) (e3 w)/u^12 := spectral_discriminant _ _ u v hu hv ne rootU rootV
    rw [productMode,Type4Chart.vand_normalize w u hu,ep]
    change -(u^6*s)^2 / (3*disc (e2 w) (e3 w)) = _
    field_simp [hd,hu] <;> ring
  have vol : D*(r*scalarJac r z/z) = -4*(K^3*s) := by
    have jac := angular_det w u v hu hv ne rootU rootV hd
    rw [Type4Chart.vand_normalize w u hu] at jac
    change (-u^6*r*scalarJac r z/(4*z))*D = K^3*(u^6*s) at jac
    have cancel : u^6*(D*(-r*scalarJac r z/(4*z))) = u^6*(K^3*s) := by
      linear_combination jac
    have vv := mul_left_cancel₀ (pow_ne_zero 6 hu) cancel
    linear_combination -4*vv
  have normalized : D*(amplitude x r z/signedRoot w u v) = 12*(K^3*(productMode w*(b/c))) := by
    calc
      _ = (D*(r*scalarJac r z/z))*(s*b/(P*c)) := by
        rw [H]
        change D*((4*r^3*(r*scalarJac r z*s^2*b/(z*P*c)))/(4*r^3*s))=_
        field_simp [hr,hz,hp,nc,hs] <;> ring
      _ = _ := by rw [vol,pm]; ring
  have eig : -3*u/v = t⁻¹ := by
    dsimp [t,r]
    field_simp [hu,hv]
  have eigen : (-3*u/v)^n=(t^n)⁻¹ := by rw [eig,inv_pow]
  apply (eq_div_iff (pow_ne_zero _ hk)).mpr
  change (12*(productMode w*(b/c)*(-3*u/v)^n))*K^3 = D*((amplitude x r z/signedRoot w u v)/t^n)
  calc
    _ = (D*(amplitude x r z/signedRoot w u v))*(t^n)⁻¹ := by rw [normalized,eigen]; ring
    _ = _ := by ring

/-- Exact pullback of the original type-211 component, with no omitted
multiplicity or r-dependent Jacobian factor. -/
theorem component_angular (r : Fin 4 → ℂ) (hp : ∏ i,r i=1) (reg : TorusComponents.IsRegular r)
    (hv : ∀ θ, Type4Chart.colorVand (torusWeights r θ)≠0) (n : ℕ) :
    TorusComponents.component r 3 (n+1) = (1/(24*Type4.angularFactor^3):ℂ) *
      ∫ θ : Phase, let w := torusWeights r θ
        orderedPairTrace (torusCoefficients r θ)
          (fun u v => (angleMatrix w u v).det*mellinWeight w (n+1) u v) ∂torusMeasure := by
  let K := Type4.angularFactor
  have eq (θ : Phase) : orderedPairTrace (torusCoefficients r θ) (markedWeight (torusWeights r θ) (n+1)) =
      (1/(12*K^3)) * orderedPairTrace (torusCoefficients r θ)
        (fun u v => (angleMatrix (torusWeights r θ) u v).det*mellinWeight (torusWeights r θ) (n+1) u v) := by
    let w := torusWeights r θ
    have hw : e4 w=1 := by simpa only [w,e4,Fin.prod_univ_four] using prod_torusWeights r hp θ
    obtain ⟨l,hi,roots⟩ := exists_simple_roots _ _ (reg θ)
    rw [orderedPairTrace_eq _ l hi roots,orderedPairTrace_eq _ l hi roots,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : i=j
    · simp [h]
    simp only [if_neg h]
    have mv := marked_volume w (l i) (l j) hw (reg θ) (hv θ) (hi.ne h) (roots i) (roots j) (n+1)
    change 12*markedWeight w (n+1) (l i) (l j)=_ at mv
    change markedWeight w (n+1) (l i) (l j)= (1/(12*K^3))*_
    linear_combination (1/12:ℂ)*mv
  rw [component_trace r hp reg hv n]
  simp_rw [eq]
  rw [integral_const_mul]
  change (1/2:ℂ)*((1/(12*K^3))*_) = (1/(24*K^3))*_
  ring

end
end P10_A264947.Type211
