import P10_A264947.Type31TorusTrace
import P10_A264947.Type211AngularChange
import P10_A264947.Type211TorusPeriod
import P10_A264947.Type31AngularForms

namespace P10_A264947.Type31
open Grid RowSpectrum RegularSpectrum TorusComponents MeasureTheory Finset
noncomputable section

def mellinWeight (w : Fin 4 → ℂ) (n : ℕ) (u v : ℂ) :=
  (u^3*v)^n*(spectralWeight (coordinates (e1 w) u v) / Type4Chart.colorVand (fun i => w i/u))

private theorem scalar_jac (r z : ℂ) (hr : r≠0) :
    Type211.scalarJac r z = (r-1)*(r-3*(z/r)+2)*(2*r^2+r-3*(z/r))/(2*r) := by
  unfold Type211.scalarJac Type211.eScale Type211.fScale Type211.er Type211.fr
    Type211.chartE Type211.chartF
  field_simp [hr]
  ring

private theorem pullback_scalar (h b s m k a : ℂ) (hs : s≠0) (hq : h*m=4*k^3*s) :
    a*(h*b/s)*m = 4*k^3*(b*a) := by
  calc
    _ = a*b*((h*m)/s) := by ring
    _ = _ := by rw [hq,mul_div_cancel_right₀ _ hs]; ring

theorem angular_volume (w : Fin 4 → ℂ) {u v : ℂ}
    (ru : u^4=e2 w*u^2+2*e3 w*u+3) (rv : v^4=e2 w*v^2+2*e3 w*v+3) (huv : u≠v)
    (hd : disc (e2 w) (e3 w)≠0) (hV : Type4Chart.colorVand w≠0) (n : ℕ) :
    mellinWeight w n u v * (Type211.angleMatrix31 w u v).det =
      4*Type4.angularFactor^3 * pairTerm w n u v := by
  have hu : u≠0 := by intro e; norm_num [e] at ru
  have hv : v≠0 := by intro e; norm_num [e] at rv
  let r := v/u
  let z := 1/u^4
  let τ := 1/(u^3*v)
  let s := Type4Chart.colorVand (fun i => w i/u)
  let J := (r-1)*(r-3*τ+2)*(2*r^2+r-3*τ)/(2*r)
  let K := Type4.angularFactor
  have hz : z≠0 := div_ne_zero one_ne_zero (pow_ne_zero _ hu)
  have ht : z/r=τ := by dsimp [r,z,τ]; field_simp [hu,hv]
  have jval : Type211.scalarJac r z=J := by rw [scalar_jac _ _ (div_ne_zero hv hu),ht]
  have det := Type211.angular_det w u v hu hv huv ru rv hd
  change (-u^6*r*Type211.scalarJac r z/(4*z))*(Type211.angleMatrix w u v).det=K^3*Type4Chart.colorVand w at det
  rw [jval] at det
  have vs := Type4Chart.vand_normalize w u hu
  change Type4Chart.colorVand w = u^6*s at vs
  have hs := right_ne_zero_of_mul (vs ▸ hV)
  have hj : J*(Type211.angleMatrix31 w u v).det=4*K^3*s := by
    rw [Type211.angleMatrix31_det]
    change J*((-r/z)*(Type211.angleMatrix w u v).det)=_
    calc
      _ = (4/u^6)*((-u^6*r*J/(4*z))*(Type211.angleMatrix w u v).det)  := by field_simp [hu,hz]
      _ = _ := by rw [det,vs]; field_simp [hu]
  let B := b1 (e1 w/u) r τ ^3 * br (e1 w/u) r τ
  have hw : spectralWeight (coordinates (e1 w) u v)=J*B  := by
    rw [spectral_weight]
    change J * b1 (e1 w/u) r τ ^3 * br (e1 w/u) r τ = J*(b1 (e1 w/u) r τ ^3*br (e1 w/u) r τ)
    rw [mul_assoc]
  rw [mellinWeight,hw]
  change (u^3*v)^n*(J*B/s)*(Type211.angleMatrix31 w u v).det=4*K^3*(B*(u^3*v)^n)
  exact pullback_scalar J B s _ K _ hs hj

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem component_moment_of_forms {r} (prod : ∏ i,r i=1) (reg : TorusComponents.IsRegular r)
    (hV : ∀ θ, Type4Chart.colorVand (torusWeights r θ)≠0)
    (forms : Fin 3 → Type211.PairForm r) (D : Fin 3 → Derivation ℂ A A)
    (E : Type211.PairEvaluation forms D)
    (hmat : ∀ p, Type211.OnPair r p → Type211.formMatrix forms p =
      Type211.angleMatrix31 (torusWeights r p.1) p.2.1 p.2.2)
    (t : Aˣ) (hx : D 0 (t:A)=0) (hr : D 1 (t:A)=0) (ht : D 2 (t:A)=t) (f : A)
    (htv : ∀ p, Type211.OnPair r p → E.val (t:A) p=1/(p.2.1^3*p.2.2))
    (hfv : ∀ p, Type211.OnPair r p → E.val f p=mellinWeight (torusWeights r p.1) 0 p.2.1 p.2.2)
    (n : ℕ) : component r 1 (n+1) = (1/(24*Type4.angularFactor^3):ℂ) *
      Mellin.moment (Type211.pairClosedPeriod reg forms D E t hx hr ht) ((n+1:ℕ):ℤ) f := by
  let exponent : ℤ := -((n+1:ℕ):ℤ)
  let g : A := (↑(t^exponent):A)*f
  have hev (p : Type211.PairPoint) (hp : Type211.OnPair r p) :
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
    simp only [exponent,zpow_neg,zpow_natCast,one_div,← inv_pow,inv_inv,mellinWeight,pow_zero,one_mul]
  let KT := 4*Type4.angularFactor^3
  have ev (θ : Phase) : Type211.pairTrace r (fun p => E.val g p*(Type211.formMatrix forms p).det) θ =
      KT*orderedPairTrace (e2 (torusWeights r θ),e3 (torusWeights r θ))
        (pairTerm (torusWeights r θ) (n+1)) := by
    change _ = KT*Type211.pairTrace r (fun p => pairTerm (torusWeights r p.1) (n+1) p.2.1 p.2.2) θ
    rw [← Type211.trace_mul]
    apply Type211.pairTrace_congr reg
    intro u v hp
    rw [hev _ hp,hmat _ hp]
    exact angular_volume _ hp.1 hp.2.1 hp.2.2 (reg θ) (hV θ) _
  rw [component_orderedPairTrace r prod reg]
  change _ = (1/(24*Type4.angularFactor^3):ℂ) *
    ∫ θ : Phase, Type211.pairTrace r (fun p => E.val g p*(Type211.formMatrix forms p).det) θ ∂torusMeasure
  simp_rw [ev]
  rw [integral_const_mul]
  dsimp only [KT]
  have hn : Type4.angularFactor≠0 := by simp [Type4.angularFactor,Real.pi_ne_zero,Complex.I_ne_zero]
  field_simp [hn]
  ring

theorem component_moment {r} (prod : ∏ i,r i=1) (reg : TorusComponents.IsRegular r)
    (hV : ∀ θ, Type4Chart.colorVand (torusWeights r θ)≠0)
    (D : Fin 3 → Derivation ℂ A A) (E : Type211.PairEvaluation (angularForms reg) D)
    (t : Aˣ) (hx : D 0 (t:A)=0) (hr : D 1 (t:A)=0) (ht : D 2 (t:A)=t) (f : A)
    (htv : ∀ p, Type211.OnPair r p → E.val (t:A) p=1/(p.2.1^3*p.2.2))
    (hfv : ∀ p, Type211.OnPair r p → E.val f p=mellinWeight (torusWeights r p.1) 0 p.2.1 p.2.2)
    (n : ℕ) : component r 1 (n+1) = (1/(24*Type4.angularFactor^3):ℂ) *
      Mellin.moment (Type211.pairClosedPeriod reg (angularForms reg) D E t hx hr ht) ((n+1:ℕ):ℤ) f :=
  component_moment_of_forms prod reg hV (angularForms reg) D E (angularForms_matrix reg)
    t hx hr ht f htv hfv n

end
end P10_A264947.Type31
