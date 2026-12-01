import P10_A264947.Type31SpectralPair
import P10_A264947.Type211TorusPairs

namespace P10_A264947.Type31
open Grid RowSpectrum RegularSpectrum TorusComponents Finset MeasureTheory
noncomputable section

/-- Mark the root used three times, followed by the root used once. -/
def pairTerm (w : Fin 4 → ℂ) (n : ℕ) (u v : ℂ) :=
  let q := coordinates (e1 w) u v
  b1 (q .X) (q .y) (q .t)^3 * br (q .X) (q .y) (q .t) * (u^3*v)^n

theorem parts_trace (w : Fin 4 → ℂ) (hw : e4 w=1) (hd : disc (e2 w) (e3 w)≠0) (n : ℕ) :
    parts w n 1 = 4*orderedPairTrace (e2 w,e3 w) (pairTerm w (n+1)) := by
  obtain ⟨l,hi,hr⟩ := exists_simple_roots (e2 w) (e3 w) hd
  have hr' : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w := by simpa only [hw,mul_one] using hr
  rw [parts_eq w l hi hr' hw hd, orderedPairTrace_eq _ l hi hr]
  change 4*(∑ i : Fin 4, ∑ j : Fin 4, if i≠j then (modes w l i*l i^n)^3*(modes w l j*l j^n) else 0) = _
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hij : i=j
  · simp [hij]
  simp only [if_pos hij,if_neg hij]
  obtain ⟨hb,hc⟩ := spectral_modes w l hi hr' hw hij
  have hm (k : Fin 4) : modes w l k*l k^n = amplitude w l k*l k^(n+1) := by
    have hk : l k≠0 := by intro hk; have e := hr k; rw [hk] at e; norm_num at e
    rw [amplitude,pow_succ]
    field_simp [hk]
  have hp : (l i^(n+1))^3 = (l i^3)^(n+1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hm,hm,pairTerm,← hb,← hc]
  simp only [mul_pow,hp]
  ring

theorem component_orderedPairTrace (r : Fin 4 → ℂ) (hp : ∏ i, r i=1) (hr : TorusComponents.IsRegular r)
    (n : ℕ) : component r 1 (n+1) = (1/6:ℂ) * ∫ θ : Phase,
      orderedPairTrace (e2 (torusWeights r θ),e3 (torusWeights r θ))
        (pairTerm (torusWeights r θ) (n+1)) ∂torusMeasure := by
  change (1/24:ℂ) * (∫ θ : Phase, parts (torusWeights r θ) n 1 ∂torusMeasure) = _
  have e : (∫ θ : Phase, parts (torusWeights r θ) n 1 ∂torusMeasure) =
      ∫ θ : Phase, 4*orderedPairTrace (e2 (torusWeights r θ),e3 (torusWeights r θ))
        (pairTerm (torusWeights r θ) (n+1)) ∂torusMeasure := by
    apply integral_congr_ae
    filter_upwards with θ
    apply parts_trace _ _ (hr θ)
    simpa only [e4,Fin.prod_univ_four] using prod_torusWeights r hp θ
  rw [e,integral_const_mul]
  ring

end
end P10_A264947.Type31
