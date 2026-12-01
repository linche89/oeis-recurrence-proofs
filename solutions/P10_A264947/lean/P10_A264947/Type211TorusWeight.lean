import P10_A264947.Type211TorusPairs
import P10_A264947.AmplitudeResultant

namespace P10_A264947.Type211
open RowSpectrum RegularSpectrum Finset MeasureTheory
noncomputable section

def rawMode (w : Fin 4 → ℂ) (u : ℂ) :=
  ((e1 w*u^3+2*e2 w*u^2+3*e3 w*u+4*e4 w)/(4*u^3-2*e2 w*u-2*e3 w))/u

theorem rawMode_eq (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w) (i : Fin 4) :
    rawMode w (l i) = RowSpectrum.amplitude w l i := by
  rw [RowSpectrum.amplitude,modes,rootDen_derivative w l hl hr]
  rfl

def productMode (w : Fin 4 → ℂ) :=
  -(Type4Chart.colorVand w)^2 / (3*disc (e2 w) (e3 w))

/-- The doubled root is u and the omitted root is v. The factor 12 is
carried outside the trace. The index is the original row length. -/
def markedWeight (w : Fin 4 → ℂ) (n : ℕ) (u v : ℂ) : ℂ :=
  productMode w * (rawMode w u/rawMode w v) * (-3*u/v)^n

private theorem fourth211 (z : Fin 4 → ℂ) (hz : ∀ i, z i ≠ 0) :
    fourthParts z 3 = 12 * ∑ i, ∑ j, if i=j then 0 else (∏ k, z k)*(z i/z j) := by
  change 12*(∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, if i≠j ∧ i≠k ∧ j<k then z i^2*z j*z k else 0) = _
  simp +decide only [Fin.sum_univ_four,Fin.prod_univ_four]
  norm_num
  field_simp [hz 0,hz 1,hz 2,hz 3]
  ring

private theorem root_ne {w : Fin 4 → ℂ} {u : ℂ} (h : u^4=e2 w*u^2+2*e3 w*u+3) : u ≠ 0 := by
  rintro rfl
  norm_num at h

theorem parts_trace (w : Fin 4 → ℂ) (hw : e4 w=1)
    (hd : disc (e2 w) (e3 w)≠0) (hv : Type4Chart.colorVand w≠0) (n : ℕ) :
    parts w n 3 = 12*orderedPairTrace (e2 w,e3 w) (markedWeight w (n+1)) := by
  obtain ⟨l,hl,hr⟩ := exists_simple_roots _ _ hd
  have hr' : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w := by simpa only [hw,mul_one] using hr
  let b := RowSpectrum.amplitude w l
  let z (i : Fin 4) := b i*(l i)^(n+1)
  have product : ∏ i,b i = productMode w := amplitude_product w l hl hr' hw
  have nzp : productMode w≠0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hv))
    (mul_ne_zero (by norm_num) hd)
  have hb (i : Fin 4) : b i≠0 :=
    Finset.prod_ne_zero_iff.mp (show (∏ i,b i) ≠ 0 by rw [product]; exact nzp) i (mem_univ i)
  have hz (i : Fin 4) : z i≠0 := mul_ne_zero (hb i) (pow_ne_zero _ (root_ne (hr i)))
  have vals : (fun i => modes w l i*l i^n) = z := by
    funext i
    dsimp only [z,b,RowSpectrum.amplitude]
    rw [pow_succ]
    field_simp [root_ne (hr i)]
  rw [parts_eq w l hl hr' hw hd,vals,fourth211 z hz,orderedPairTrace_eq _ l hl hr]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i=j
  · simp [h]
  simp only [if_neg h,z,prod_mul_distrib,prod_pow,root_product w l hl hr',hw,mul_one,product,
    markedWeight,rawMode_eq w l hl hr',div_pow,mul_pow]
  dsimp only [b]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The literal fourth component of the torus decomposition is the integral
over the twelve ordered choices of doubled and omitted roots. -/
theorem component_trace (r : Fin 4 → ℂ) (hp : ∏ i, r i=1) (reg : TorusComponents.IsRegular r)
    (hv : ∀ θ, Type4Chart.colorVand (torusWeights r θ)≠0) (n : ℕ) :
    TorusComponents.component r 3 (n+1) = (1/2:ℂ) * ∫ θ : Phase,
      orderedPairTrace (torusCoefficients r θ) (markedWeight (torusWeights r θ) (n+1)) ∂torusMeasure := by
  change (1/24:ℂ) * (∫ θ, parts (torusWeights r θ) n 3 ∂torusMeasure) = _
  have he (θ : Phase) : parts (torusWeights r θ) n 3 = 12 * orderedPairTrace
      (torusCoefficients r θ) (markedWeight (torusWeights r θ) (n+1)) := by
    apply parts_trace _ _ (reg θ) (hv θ)
    simpa only [e4,Fin.prod_univ_four] using prod_torusWeights r hp θ
  simp_rw [he]
  rw [integral_const_mul]
  ring

end
end P10_A264947.Type211
