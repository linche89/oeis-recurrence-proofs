import P10_A264947.Type211AdmissibleNorm

namespace P10_A264947.Type211.Admissible
open Finset MvPolynomial RowSpectrum P10_A264947.Admissible

noncomputable section

def elementaryTuple {R : Type*} [CommRing R] (l : Fin 4 → R) : Fin 4 → R :=
  ![e1 l,e2 l,e3 l,e4 l]

def spectrumParameters {R : Type*} [CommRing R] (E F : R) : Fin 4 → R := ![0,-E,2*F,-3]

private theorem e1_four {R : Type*} [CommRing R] (l : Fin 4 → R) :
    e1 l = l 0+l 1+l 2+l 3 := rfl

theorem elementary_values (l : Fin 4 → ℂ) :
    (fun i : Fin 4 => aeval l (esymm (Fin 4) ℂ (i.val+1))) = elementaryTuple l := by
  classical
  have p1 : powersetCard 1 (univ : Finset (Fin 4)) = {{0},{1},{2},{3}} := by decide
  have p2 : powersetCard 2 (univ : Finset (Fin 4)) = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide
  have p3 : powersetCard 3 (univ : Finset (Fin 4)) = {{0,1,2},{0,1,3},{0,2,3},{1,2,3}} := by decide
  have p4 : powersetCard 4 (univ : Finset (Fin 4)) = {{0,1,2,3}} := by decide
  funext i
  fin_cases i <;> simp +decide [esymm,p1,p2,p3,p4,elementaryTuple,e1_four,e2,e3,e4] <;> ring

/-- Vieta's four elementary symmetric functions on an arbitrary enumeration
of the spectral roots of the product-one quartic. -/
theorem elementary_spectrum (w l : Fin 4 → ℂ) (hw : e4 w=1) (hl : Function.Injective l)
    (hr : ∀ i,l i^4=e2 w*l i^2+2*e3 w*l i+3) :
    elementaryTuple l = spectrumParameters (e2 w) (e3 w) := by
  have hp := root_poly w l hl (fun i => by simpa only [hw,mul_one] using hr i)
  have eqn (x : ℂ) : (e1 l)*x^3 + (-(e2 w)-e2 l)*x^2 + (e3 l-2*e3 w)*x +
      (-3-e4 l)=0 := by
    have h := congrArg (Polynomial.eval x) hp
    simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C,Fin.prod_univ_four,hw,mul_one] at h
    simp only [e1_four,e2,e3,e4] at h ⊢
    linear_combination h
  have h0 := eqn 0
  have h1 := eqn 1
  have hn := eqn (-1)
  have h2 := eqn 2
  funext i
  fin_cases i
  · change e1 l=0
    linear_combination (h2-3*h1-hn+3*h0)/6
  · change e2 l= -(e2 w)
    linear_combination -(h1+hn-2*h0)/2
  · change e3 l=2*e3 w
    linear_combination (h1-hn)/2-(h2-3*h1-hn+3*h0)/6
  · change e4 l= -3
    linear_combination -h0

def rootDivisor (kind : PairKind) (e : Grid.Expr) : Laurent3 :=
  aeval (spectrumParameters (e2 weightVariables) (e3 weightVariables)) (descendedNorm kind e)

theorem rootDivisor_value (kind : PairKind) (e : Grid.Expr) (w l : Fin 4 → ℂ)
    (hw : ∏ i,w i=1) (hc : elementaryTuple l = spectrumParameters (e2 w) (e3 w)) :
    P10_A264947.Admissible.value (rootDivisor kind e) w = pairNorm kind e l := by
  rw [← atWeights_apply w hw,rootDivisor,MvPolynomial.comp_aeval_apply]
  have v : (fun i => atWeights w hw (spectrumParameters (e2 weightVariables) (e3 weightVariables) i)) =
      spectrumParameters (e2 w) (e3 w) := by
    funext i
    fin_cases i <;> simp [spectrumParameters,e2,e3,atWeights_variable,map_ofNat]
  rw [v,←hc,←elementary_values,descendedNorm_value]

theorem rootDivisor_nonvanishing (kind : PairKind) (e : Grid.Expr) (w l : Fin 4 → ℂ)
    (hw : ∏ i,w i=1) (hl : Function.Injective l) (hr : ∀ i,l i^4=e2 w*l i^2+2*e3 w*l i+3)
    (hd : P10_A264947.Admissible.value (rootDivisor kind e) w≠0) {i j : Fin 4} (hij : i≠j) :
    e.eval (pairChart kind l i j) ≠ 0 := by
  have hw' : e4 w=1 := by simpa only [Fin.prod_univ_four,e4] using hw
  rw [rootDivisor_value kind e w l hw (elementary_spectrum w l hw' hl hr)] at hd
  have hi := Finset.prod_ne_zero_iff.mp hd i (mem_univ i)
  have hj := Finset.prod_ne_zero_iff.mp hi j (mem_univ j)
  simpa only [if_neg hij] using hj

end
end P10_A264947.Type211.Admissible
