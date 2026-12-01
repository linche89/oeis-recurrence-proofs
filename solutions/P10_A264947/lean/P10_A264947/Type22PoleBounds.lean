import P10_A264947.Type22Chart

/-! A coefficient neighborhood excluding the parameter poles of the actual type-22 cover. -/
namespace P10_A264947.Type22Chart
open RowSpectrum TorusComponents
noncomputable section

/-- Open condition on the two coefficients of the row quartic. It need
only hold pointwise on the chosen integration torus. -/
def PairGap (e f : ℂ) := 400^2*(‖e‖+400)<4*‖f‖^2

theorem open_pairGap : IsOpen {q : ℂ × ℂ | PairGap q.1 q.2} := by
  unfold PairGap
  exact isOpen_lt (by fun_prop) (by fun_prop)

theorem base_pairGap (θ : Phase) :
    PairGap (e2 (torusWeights baseRadii θ)) (e3 (torusWeights baseRadii θ)) := by
  obtain ⟨he,hf⟩ := base_coefficient_bounds θ
  let w := torusWeights baseRadii θ
  have h : (5*10^9:ℝ)^2 ≤ ‖e3 w‖^2 := by gcongr
  change 400^2*(‖e2 w‖+400)<4*‖e3 w‖^2
  change ‖e2 w‖ ≤ 2*10^9 at he
  linarith

/-- A root product either has modulus below 1/100 or above 100, uniformly
throughout the open coefficient region. The estimate follows directly
from the sextic, after division by the cube of the pair product. -/
theorem pair_product_gap (e f p : ℂ) (hp : p ≠ 0) (h : pairPolynomial e f p=0) (hg : PairGap e f) :
    ‖p‖ < 1/100 ∨ 100 < ‖p‖ := by
  by_contra! contra
  obtain ⟨lo,hi⟩ := contra
  have eq : (p+e-3/p)*(p+3/p)^2=4*f^2 := by
    unfold pairPolynomial at h
    field_simp [hp]
    linear_combination h
  have pn := norm_pos_iff.mpr hp
  have third : ‖(3:ℂ)/p‖ ≤ 300 := by
    rw [norm_div]
    norm_num
    apply (div_le_iff₀ pn).2
    linarith
  have h1 : ‖p+e-3/p‖ ≤ ‖e‖+400 := by
    linarith [norm_sub_le (p+e) ((3:ℂ)/p),norm_add_le p e]
  have h2 : ‖p+3/p‖ ≤ 400 := by linarith [norm_add_le p ((3:ℂ)/p)]
  have h3 : ‖p+e-3/p‖*‖p+3/p‖^2 ≤ (‖e‖+400)*400^2 := by gcongr
  have hn := congrArg norm eq
  norm_num only [norm_mul,norm_pow,Complex.norm_ofNat] at hn
  unfold PairGap at hg
  linarith

theorem mellin_parameter_gap (e f p : ℂ) (hp : p ≠ 0) (h : pairPolynomial e f p=0) (hg : PairGap e f) :
    ‖Tc p‖ ≤ 1/1000 ∨ 1000 ≤ ‖Tc p‖ := by
  have pn := norm_pos_iff.mpr hp
  rw [Tc,norm_div,norm_one,norm_pow]
  rcases pair_product_gap e f p hp h hg with hs|hl
  · right
    apply (le_div_iff₀ (sq_pos_of_pos pn)).2
    have hsq : ‖p‖^2 ≤ (1/100:ℝ)^2 := by gcongr
    linarith
  · left
    apply (div_le_iff₀ (sq_pos_of_pos pn)).2
    have hsq : (100:ℝ)^2 ≤ ‖p‖^2 := by gcongr
    linarith

end
end P10_A264947.Type22Chart
