import P10_A264947.Type211TorusModes
import P10_A264947.Type211RootDiscriminant

namespace P10_A264947.Type211
open RowSpectrum RegularSpectrum Finset Polynomial

theorem rawMode_ne_zero (w : Fin 4 → ℂ) (hw : e4 w=1) (hd : disc (e2 w) (e3 w)≠0)
    (hV : Type4Chart.colorVand w≠0) (u : ℂ) (hu : u^4=e2 w*u^2+2*e3 w*u+3) :
    rawMode w u ≠ 0 := by
  obtain ⟨l,hl,hr⟩ := exists_simple_roots _ _ hd
  have hh : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w := by simpa only [hw,mul_one] using hr
  have poly := congrArg (Polynomial.eval u) (root_poly w l hl hh)
  simp only [eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_prod,hw,mul_one,hu,sub_self] at poly
  obtain ⟨i,_,he⟩ := Finset.prod_eq_zero_iff.mp poly.symm
  rw [sub_eq_zero.mp he,rawMode_eq w l hl hh i]
  have ne : (∏ k,RowSpectrum.amplitude w l k) ≠ 0 := by
    rw [amplitude_product w l hl hh hw]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hV)) (mul_ne_zero (by norm_num) hd)
  exact prod_ne_zero_iff.mp ne i (mem_univ _)

/-- All spectral-weight denominators, before Hermite reduction. -/
structure WeightRegular (x r z : ℂ) : Prop where
  ratio : r≠0
  scale : z≠0
  amplitude : amplitudeDen r z≠0
  jacobian : chartAt r z 12≠0
  discriminant_num : chartAt r z 13≠0
  discriminant_den : chartAt r z 14≠0
  b1 : chartAt r z 17≠0
  br : modeNumerator 18 x r z≠0
  br_den : chartAt r z 20≠0

theorem amplitude_poles (w : Fin 4 → ℂ) (u v : ℂ) (hw : e4 w=1)
    (hd : disc (e2 w) (e3 w)≠0) (hV : Type4Chart.colorVand w≠0) (huv : u≠v)
    (rootU : u^4=e2 w*u^2+2*e3 w*u+3) (rootV : v^4=e2 w*v^2+2*e3 w*v+3) :
    WeightRegular (e1 w/u) (v/u) (1/u^4) := by
  have hu : u≠0 := by intro he; norm_num [he] at rootU
  have hv : v≠0 := by intro he; norm_num [he] at rootV
  have hr := div_ne_zero hv hu
  have hz := div_ne_zero (by norm_num : (1:ℂ)≠0) (pow_ne_zero 4 hu)
  obtain ⟨p13,p14⟩ := spectral_discriminant_ne _ _ u v hu hv huv rootU rootV hd
  obtain ⟨p10,p12,p17,p20⟩ := spectral_weight_poles _ _ hr hz p13
  refine ⟨hr,hz,p10,p12,p13,p14,p17,?_,p20⟩
  intro hn
  have hmode := (markedModes w u v hw hu hv huv hd rootU rootV p17 p20).2
  exact rawMode_ne_zero w hw hd hV v rootV (hmode.trans (by rw [hn,zero_div]))

end P10_A264947.Type211
