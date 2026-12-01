import P10_A264947.Type4PoleDivisor
import P10_A264947.Type4Amplitude
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Elimination of the root variable in the pole G(e₃/u³,u⁻⁴) of the Hermite connection. -/

namespace P10_A264947.Type4
open Polynomial Admissible Finset RowSpectrum

/-- Multiplication by u³² clears the four factors of G. The individual powers
are 4, 8, 8 and 12. -/
def clearedHermiteG {R : Type*} [CommRing R] (f u : R) : R :=
  (f*u+3+u^4) * (f^2*u^2+4*f*u+4-4*u^4) * (f^2*u^2+12*f*u+36-4*u^4) *
    (8*f^3*u^3+(36-u^4)*f^2*u^2+(54-30*u^4)*f*u+27+18*u^4+3*u^8)

theorem clear_hermiteG (f u : ℂ) (hu : u ≠ 0) :
    u^32 * hermitePoleProduct (f/u^3) ((u^4)⁻¹) = clearedHermiteG f u := by
  unfold hermitePoleProduct clearedHermiteG
  field_simp [hu]

private noncomputable def characteristic {R : Type*} [CommRing R] (e f : R) : R[X] :=
  X^4-C e*X^2-2*C f*X-3

private noncomputable def polePoly {R : Type*} [CommRing R] (f : R) : R[X] :=
  clearedHermiteG (C f) X

private theorem char_eval (e f u : ℂ) : (characteristic e f).eval u = u^4-e*u^2-2*f*u-3 := by
  simp [characteristic]

private theorem pole_eval (f u : ℂ) : (polePoly f).eval u = clearedHermiteG f u := by
  simp [polePoly,clearedHermiteG]

private theorem characteristic_map {R K : Type*} [CommRing R] [CommRing K] (φ : R →+* K) (e f : R) :
    (characteristic e f).map φ = characteristic (φ e) (φ f) := by
  simp [characteristic, Polynomial.map_ofNat]

private theorem polePoly_map {R K : Type*} [CommRing R] [CommRing K] (φ : R →+* K) (f : R) :
    (polePoly f).map φ = polePoly (φ f) := by
  simp [polePoly,clearedHermiteG,Polynomial.map_ofNat]

noncomputable def hermiteResultant : Laurent3 :=
  (characteristic (e2 weightVariables) (e3 weightVariables)).resultant
    (polePoly (e3 weightVariables)) 4 20

theorem hermiteResultant_value (w : Fin 4 → ℂ) (hw : ∏ i,w i=1) :
    value hermiteResultant w = (characteristic (e2 w) (e3 w)).resultant (polePoly (e3 w)) 4 20 := by
  let L := atWeights w hw
  have elem2 : L (e2 weightVariables) = e2 w := by simp [L,e2,atWeights_variable]
  have elem3 : L (e3 weightVariables) = e3 w := by simp [L,e3,atWeights_variable]
  rw [← atWeights_apply w hw]
  unfold hermiteResultant
  change L.toRingHom _ = _
  rw [← resultant_map_map, characteristic_map, polePoly_map]
  change (characteristic (L (e2 weightVariables)) (L (e3 weightVariables))).resultant
    (polePoly (L (e3 weightVariables))) 4 20 = _
  rw [elem2,elem3]

private theorem resultant_regular (e f : ℂ) :
    (characteristic e f).resultant (polePoly f) 4 20 ≠ 0 ↔
      ∀ u : ℂ, u^4 = e*u^2+2*f*u+3 → clearedHermiteG f u ≠ 0 := by
  let p := characteristic e f
  have hd : p.natDegree = 4 := by unfold p characteristic; compute_degree!
  have hp : p ≠ 0 := by intro h; simp [h] at hd
  have hq : (polePoly f).natDegree ≤ 20 := by unfold polePoly clearedHermiteG; compute_degree
  change p.resultant (polePoly f) 4 20 ≠ 0 ↔ _
  rw [show p.resultant (polePoly f) 4 20 = p.resultant (polePoly f) p.natDegree 20 by rw [hd],
    resultant_eq_prod_eval _ _ 20 hq (IsAlgClosed.splits p)]
  have coeff : p.leadingCoeff^20 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp)
  rw [mul_ne_zero_iff, and_iff_right coeff]
  constructor
  · intro h u hu hc
    apply h
    apply Multiset.prod_eq_zero_iff.mpr
    apply Multiset.mem_map.mpr
    refine ⟨u,(mem_roots hp).mpr ?_,(pole_eval f u).trans hc⟩
    change (characteristic e f).eval u=0
    rw [char_eval]
    linear_combination hu
  · intro h hz
    obtain ⟨u,hu,he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    have hroot := (mem_roots hp).mp hu
    change (characteristic e f).eval u=0 at hroot
    rw [char_eval] at hroot
    exact h u (by linear_combination hroot) ((pole_eval f u).symm.trans he)

private theorem witness_no_pole (u : ℂ) (h : u^4 = (-17/4)*u^2+2*0*u+3) :
    clearedHermiteG 0 u ≠ 0 := by
  have eq : 4*(3-u^4)=17*u^2 := by linear_combination -4*h
  have barrier : (4*(3-u^4))^2-17^2*u^4 = 0 := by rw [eq]; ring
  have hm : u^4 ≠ -3 := by intro h; rw [h] at barrier; norm_num at barrier
  have h1 : u^4 ≠ 1 := by intro h; rw [h] at barrier; norm_num at barrier
  have h9 : u^4 ≠ 9 := by intro h; rw [h] at barrier; norm_num at barrier
  rw [show clearedHermiteG 0 u = 48*(u^4+3)^3*(u^4-1)*(u^4-9) by unfold clearedHermiteG; ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by
    intro hz; exact hm (eq_neg_of_add_eq_zero_left hz)))) (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr h9)

theorem hermiteResultant_ne_zero : hermiteResultant ≠ 0 := by
  let w : Fin 4 → ℂ := ![2,-2,1/2,-1/2]
  have w0 : w 0=2 := rfl
  have w1 : w 1= -2 := rfl
  have w2 : w 2=1/2 := rfl
  have w3 : w 3= -1/2 := rfl
  have hw : ∏ i,w i=1 := by rw [Fin.prod_univ_four,w0,w1,w2,w3]; norm_num
  have hE : e2 w= -17/4 := by unfold e2; rw [w0,w1,w2,w3]; norm_num
  have hF : e3 w=0 := by unfold e3; rw [w0,w1,w2,w3]; norm_num
  have hn : value hermiteResultant w ≠ 0 := by
    rw [hermiteResultant_value w hw,resultant_regular,hE,hF]
    exact witness_no_pole
  intro h
  apply hn
  simp [h,value]

theorem hermiteG_on_root {w : Fin 4 → ℂ} (hw : ∏ i,w i=1) (hR : value hermiteResultant w ≠ 0)
    {u : ℂ} (hu : u^4=e2 w*u^2+2*e3 w*u+3) :
    hermitePoleProduct (e3 w/u^3) ((u^4)⁻¹) ≠ 0 := by
  rw [hermiteResultant_value w hw,resultant_regular] at hR
  have hu0 : u ≠ 0 := by intro h; subst u; norm_num at hu
  intro h
  apply hR u hu
  rw [← clear_hermiteG _ _ hu0,h,mul_zero]

end P10_A264947.Type4
