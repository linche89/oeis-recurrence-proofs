import P10_A264947.Type22PhysicalJets
import P10_A264947.Type22PoleBounds
import P10_A264947.QuadraticChartPairData

namespace P10_A264947.Type22.Physical
open RowSpectrum RegularSpectrum TorusComponents TracePullback Type211 Type22Chart QuadraticChart
noncomputable section

/-- The contour conditions needed by the marked-pair coordinates. -/
structure Torus (r : Fin 4 → ℂ) : Prop where
  regular : TorusComponents.IsRegular r
  product : ∏ i, r i = 1
  vand : ∀ θ, Type4Chart.colorVand (torusWeights r θ) ≠ 0
  gap : ∀ θ, PairGap (e2 (torusWeights r θ)) (e3 (torusWeights r θ))

theorem base : Torus baseRadii := ⟨base_regular,baseRadii_prod,base_vand_ne,base_pairGap⟩

variable {r : Fin 4 → ℂ}

def sumJet (T : Torus r) : PairSecond r :=
  (PairSecond.left (rootSecond T.regular)).add (PairSecond.right (rootSecond T.regular))

def productJet (T : Torus r) : PairSecond r :=
  (PairSecond.left (rootSecond T.regular)).mul (PairSecond.right (rootSecond T.regular))

theorem third_ne (T : Torus r) (θ : Phase) : e3 (torusWeights r θ) ≠ 0 := by
  intro bad
  have h := T.gap θ
  unfold PairGap at h
  rw [bad,norm_zero] at h
  nlinarith [norm_nonneg (e2 (torusWeights r θ))]

theorem sum_ne (T : Torus r) (p : PairPoint) (hp : OnPair r p) : p.2.1+p.2.2 ≠ 0 := by
  intro h
  have hf := (pair_coordinates hp.2.2 hp.1 hp.2.1).2
  change e3 (torusWeights r p.1) = Type22Chart.chartF (p.2.1+p.2.2) (p.2.1*p.2.2) at hf
  exact third_ne T p.1 (by simpa [h,Type22Chart.chartF] using hf)

theorem product_ne (p : PairPoint) (h : OnPair r p) : p.2.1*p.2.2 ≠ 0 :=
  mul_ne_zero (root_ne_zero h.1) (root_ne_zero h.2.1)

theorem nonzero_factors (T : Torus r) (p : PairPoint) (hp : OnPair r p) :
    let y := Yc (p.2.1+p.2.2) (p.2.1*p.2.2)
    y-4 ≠ 0 ∧ H y (Tc (p.2.1*p.2.2)) ≠ 0 := by
  obtain ⟨he,hf⟩ := pair_coordinates hp.2.2 hp.1 hp.2.1
  change e2 (torusWeights r p.1) = Type22Chart.chartE (p.2.1+p.2.2) (p.2.1*p.2.2) at he
  change e3 (torusWeights r p.1) = Type22Chart.chartF (p.2.1+p.2.2) (p.2.1*p.2.2) at hf
  have hr := T.regular p.1
  change disc (e2 (torusWeights r p.1)) (e3 (torusWeights r p.1)) ≠ 0 at hr
  rw [he,hf,spectral_discriminant _ _ (product_ne p hp)] at hr
  dsimp only
  constructor <;> intro h <;> simp [h] at hr

def invSumJet (T : Torus r) := (sumJet T).inv (sum_ne T)
def invProductJet (T : Torus r) := (productJet T).inv (fun p h => product_ne p h)

def xJet (T : Torus r) := (PairSecond.left (elementaryA r)).mul (invSumJet T)
def yJet (T : Torus r) := ((sumJet T).mul (sumJet T)).mul (invProductJet T)
def tJet (T : Torus r) := (invProductJet T).mul (invProductJet T)
def jets (T : Torus r) : Fin 3 → PairSecond r := ![xJet T,yJet T,tJet T]

def point (T : Torus r) (p : PairPoint) (j : Fin 3) := (jets T j).first.val p

theorem point_eq (T : Torus r) (p : PairPoint) : point T p =
    ![Xc (e1 (torusWeights r p.1)) (p.2.1+p.2.2),Yc (p.2.1+p.2.2) (p.2.1*p.2.2),Tc (p.2.1*p.2.2)] := by
  funext j
  fin_cases j
  · change (elementaryA r).first.val (p.1,p.2.1) * (p.2.1+p.2.2)⁻¹ = _
    rw [elementaryA_val]
    rfl
  · change (p.2.1+p.2.2)*(p.2.1+p.2.2)*(p.2.1*p.2.2)⁻¹ = Yc _ _
    simp only [Yc,pow_two,div_eq_mul_inv]
  · change (p.2.1*p.2.2)⁻¹*(p.2.1*p.2.2)⁻¹ = Tc _
    simp [Tc,pow_two,mul_inv_rev]

theorem t_ne (T : Torus r) (p : PairPoint) (hp : OnPair r p) : point T p 2 ≠ 0 := by
  change (p.2.1*p.2.2)⁻¹*(p.2.1*p.2.2)⁻¹ ≠ 0
  exact mul_ne_zero (inv_ne_zero (product_ne p hp)) (inv_ne_zero (product_ne p hp))

def forms (T : Torus r) : Fin 3 → PairForm r :=
  ![(xJet T).differential,(yJet T).differential,(tJet T).logDifferential (t_ne T)]

theorem point_speed (T : Torus r) (j : Fin 3) : PairGradient r (fun p => point T p j)
    (fun k p => pairSpeeds (forms T) (point T) p k j) := by
  intro k θ x u v
  dsimp only
  intro hp du dv
  let p : PairPoint := (angleShift k x+θ,u x,v x)
  have h := (jets T j).first.gradient k θ x u v hp du dv
  apply h.congr_deriv
  change (jets T j).first.d k p = pairSpeeds (forms T) (point T) p k j
  rw [(jets T j).first_eq]
  fin_cases j
  · rfl
  · rfl
  · change ((tJet T).partials k).val p = point T p 2 *
      (((tJet T).partials k).val p * (point T p 2)⁻¹)
    field_simp [t_ne T p hp]

theorem point_continuous (T : Torus r) (p : PairPoint) (h : OnPair r p) : ContinuousAt (point T) p :=
  continuousAt_pi.mpr (fun j => (jets T j).first.regular p h)

end
end P10_A264947.Type22.Physical
