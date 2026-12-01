import P10_A264947.RootTrace
import P10_A264947.Type4Quartic
import P10_A264947.TorusComponents

namespace P10_A264947.Type4
open RowSpectrum RegularSpectrum Finset MeasureTheory

/-- The original single-root summand before changing the logarithmic volume
form. Its index is the actual row length. -/
noncomputable def spectralWeight (w : Fin 4 → ℂ) (n : ℕ) (u : ℂ) : ℂ :=
  let x := Type4Chart.chartX w u
  let y := Type4Chart.chartY w u
  let t := Type4Chart.chartT u
  ((x+2-y-2*t)/(2*(1+y+3*t)))^4 * u^(4*n)

theorem parts_trace (w : Fin 4 → ℂ) (hw : e4 w=1) (hd : disc (e2 w) (e3 w)≠0)
    (n : ℕ) : parts w n 0 = rootTrace (e2 w,e3 w) (spectralWeight w (n+1)) := by
  obtain ⟨l,hi,hr⟩ := exists_simple_roots (e2 w) (e3 w) hd
  have hr' : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w := by
    simpa only [hw,mul_one] using hr
  rw [parts_eq w l hi hr' hw hd, rootTrace_eq _ l hi hr]
  change (∑ i, (modes w l i*l i^n)^4) = _
  apply sum_congr rfl
  intro i _
  have nz : l i ≠ 0 := by
    intro he
    have := hr i
    rw [he] at this
    norm_num at this
  change _ = ((Type4Chart.chartX w (l i)+2-Type4Chart.chartY w (l i)-2*Type4Chart.chartT (l i)) /
    (2*(1+Type4Chart.chartY w (l i)+3*Type4Chart.chartT (l i))))^4 * l i^(4*(n+1))
  rw [← Type4Chart.amplitude_chart w l hi hr' hw hd i, amplitude, mul_comm 4 (n+1),
    pow_mul, pow_succ, ← mul_pow]
  field_simp [nz]
  rw [pow_succ (l i) n, mul_pow]
  ring

/-- The actual type-4 component is a Haar integral of a globally defined
finite trace on any regular product-one torus. -/
theorem component_rootTrace (r : Fin 4 → ℂ) (hp : ∏ i, r i=1) (hr : TorusComponents.IsRegular r)
    (n : ℕ) : TorusComponents.component r 0 (n+1) =
      (1/24:ℂ) * ∫ θ : Phase, rootTrace (e2 (torusWeights r θ),e3 (torusWeights r θ))
        (spectralWeight (torusWeights r θ) (n+1)) ∂torusMeasure := by
  change _ * (∫ θ : Phase, parts (torusWeights r θ) n 0 ∂torusMeasure) = _
  congr 1
  apply integral_congr_ae
  filter_upwards with θ
  apply parts_trace _ _ (hr θ)
  simpa only [e4, Fin.prod_univ_four] using prod_torusWeights r hp θ

end P10_A264947.Type4
