import P10_A264947.Type211TorusIntegral
import P10_A264947.Type211TorusPeriod

namespace P10_A264947.Type211
open RowSpectrum RegularSpectrum MeasureTheory Finset

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The actual fourth spectral component equals a normalized moment of the
closed marked-pair period. The algebra and its three derivations can be
chosen on the common regular locus of the Hermite certificate. -/
theorem component_moment {r} (prod : ∏ i,r i=1) (reg : TorusComponents.IsRegular r)
    (hV : ∀ θ, Type4Chart.colorVand (torusWeights r θ)≠0)
    (D : Fin 3 → Derivation ℂ A A) (E : PairEvaluation (angularForms reg) D)
    (t : Aˣ) (hx : D 0 (t:A)=0) (hz : D 1 (t:A)=0) (ht : D 2 (t:A)=t)
    (f : A) (htv : ∀ p, OnPair r p → E.val (t:A) p = -(p.2.2/p.2.1)/3)
    (hfv : ∀ p, OnPair r p → E.val f p = mellinWeight (torusWeights r p.1) 0 p.2.1 p.2.2)
    (n : ℕ) : TorusComponents.component r 3 (n+1) =
        (1/(24*Type4.angularFactor^3):ℂ) *
          Mellin.moment (pairClosedPeriod reg (angularForms reg) D E t hx hz ht) ((n+1:ℕ):ℤ) f := by
  let exponent : ℤ := -((n+1:ℕ):ℤ)
  let g : A := (↑(t^exponent):A)*f
  have hev (p : PairPoint) (hp : OnPair r p) :
      E.val g p=mellinWeight (torusWeights r p.1) (n+1) p.2.1 p.2.2 := by
    obtain ⟨φ,he⟩ := E.atPair p hp
    have hu : φ (↑(t^exponent):A) = (φ (t:A))^exponent := by
      calc
        _ = ((Units.map φ.toMonoidHom (t^exponent) : ℂˣ):ℂ) := rfl
        _ = _ := by rw [map_zpow,Units.val_zpow_eq_zpow_val]; rfl
    have ht' := (he _).symm.trans (htv p hp)
    have hf' := (he _).symm.trans (hfv p hp)
    rw [he]
    dsimp only [g]
    rw [map_mul,hu,ht',hf']
    simp only [exponent,zpow_neg,zpow_natCast]
    simp [mellinWeight,div_eq_mul_inv,mul_comm]
  rw [component_angular r prod reg hV n]
  congr 1
  change (∫ θ : Phase, _ ∂torusMeasure) =
    ∫ θ : Phase, pairTrace r (fun p => E.val g p*(formMatrix (angularForms reg) p).det) θ ∂torusMeasure
  apply integral_congr_ae
  filter_upwards with θ
  apply pairTrace_congr reg (f := fun p => (angleMatrix (torusWeights r p.1) p.2.1 p.2.2).det*
    mellinWeight (torusWeights r p.1) (n+1) p.2.1 p.2.2)
  intro u v hp
  have hJ := angularForms_matrix reg (θ,u,v) hp
  change formMatrix (angularForms reg) (θ,u,v) = _ at hJ
  rw [hev _ hp,hJ]
  ring

end P10_A264947.Type211
