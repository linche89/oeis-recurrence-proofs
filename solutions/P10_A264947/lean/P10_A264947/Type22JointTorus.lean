import P10_A264947.Type211AdmissibleCharts
import P10_A264947.Type22HermiteRegular
import P10_A264947.Type22LargeRadii
import P10_A264947.Type22PseudoCompression

namespace P10_A264947.Type211.Admissible
open Grid RowSpectrum Type22Chart Finset

/-- The same radii already selected for the three other Hermite certificates
keep the type-22 parameter in the two certified pole-free disks. -/
theorem JointTorus.regular22 {r : Fin 4 → ℝ} (torus : JointTorus r) (θ : Phase) (u v : ℂ)
    (huv : u≠v) (hu : let w := torusWeights (fun i => (r i:ℂ)) θ; u^4=e2 w*u^2+2*e3 w*u+3)
    (hv : let w := torusWeights (fun i => (r i:ℂ)) θ; v^4=e2 w*v^2+2*e3 w*v+3) :
    let w := torusWeights (fun i => (r i:ℂ)) θ
    Type22.Hermite.ChartRegular (coords (Xc (e1 w) (u+v)) (Yc (u+v) (u*v)) (Tc (u*v)))
      (4*(Type4Chart.colorVand w/(u*v)^3)) := by
  let w := torusWeights (fun i => (r i:ℂ)) θ
  have prod : ∏ i,(r i:ℂ)=1 := by exact_mod_cast torus.product
  have hw : e4 w=1 := by simpa only [e4,Fin.prod_univ_four] using prod_torusWeights _ prod θ
  exact Type22.Hermite.physical_regular_of_gap w hw (torus.regular θ)
    (torus.type4 θ u hu).distinct_colors
    (pairGap_large_radii r torus.positive torus.product torus.large θ) huv hu hv

/-- The only scalar needed for the compressed type-22 operator is a unit
on each of these same sheets. -/
theorem JointTorus.leading22 {r : Fin 4 → ℝ} (torus : JointTorus r) (θ : Phase) (u v : ℂ)
    (huv : u≠v) (hu : let w := torusWeights (fun i => (r i:ℂ)) θ; u^4=e2 w*u^2+2*e3 w*u+3)
    (hv : let w := torusWeights (fun i => (r i:ℂ)) θ; v^4=e2 w*v^2+2*e3 w*v+3) :
    IsUnit (EulerAction.val (Tc (u*v)) Type22.Ore.leadingRow) := by
  let w := torusWeights (fun i => (r i:ℂ)) θ
  have gap : PairGap (e2 w) (e3 w) := pairGap_large_radii r torus.positive torus.product torus.large θ
  have hf : e3 w≠0 := by
    intro h
    unfold PairGap at gap
    rw [h,norm_zero] at gap
    nlinarith only [gap,norm_nonneg (e2 w)]
  have nonzero (x : ℂ) (eqn : x^4=e2 w*x^2+2*e3 w*x+3) : x≠0 := by rintro rfl; norm_num at eqn
  have hp := mul_ne_zero (nonzero u hu) (nonzero v hv)
  have ht := mellin_parameter_gap _ _ (u*v) hp ((product_resolvent hf huv hu hv).2.2) gap
  exact isUnit_iff_ne_zero.mpr (Type22.Ore.leading_regular _ (div_ne_zero one_ne_zero (pow_ne_zero _ hp)) ht)

end P10_A264947.Type211.Admissible
