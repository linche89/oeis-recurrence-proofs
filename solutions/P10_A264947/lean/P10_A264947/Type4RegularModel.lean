import P10_A264947.RationalHermite

/-! All operations in the compressed certificate restrict to the finite
algebra of chart functions regular on the admissible torus. -/
namespace P10_A264947.Type4.RationalChart
open Grid Hermite Mellin Finset
noncomputable section

abbrev carrierAlgebra := chartAlgebra ℂ genericCoords genericRoot
abbrev Carrier := ↥carrierAlgebra

def coordDer (a : Axis) : Derivation ℂ Carrier Carrier where
  toFun f := ⟨chartDeriv a f.val, chartAlgebra_chartDeriv a f.property⟩
  map_add' x y := Subtype.ext (map_add (chartDeriv a) x.val y.val)
  map_smul' c x := Subtype.ext ((chartDeriv a).map_smul c x.val)
  map_one_eq_zero' := Subtype.ext (chartDeriv a).map_one_eq_zero
  leibniz' x y := Subtype.ext ((chartDeriv a).leibniz x.val y.val)

def parameterUnit : Carrierˣ where
  val := ⟨genericCoords .t,coordinate_mem genericCoords genericRoot .t⟩
  inv := ⟨(genericCoords .t)⁻¹,pole_inverse_mem genericCoords genericRoot .parameter⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ generic_t_ne)
  inv_val := Subtype.ext (inv_mul_cancel₀ generic_t_ne)

def periodDerivs : Fin 3 → Derivation ℂ Carrier Carrier :=
  ![coordDer .X, coordDer .y, (parameterUnit : Carrier) • coordDer .t]

theorem periodDerivs_t :
    periodDerivs 0 (parameterUnit:Carrier)=0 ∧ periodDerivs 1 (parameterUnit:Carrier)=0 ∧
    periodDerivs 2 (parameterUnit:Carrier)=parameterUnit := by
  refine ⟨Subtype.ext (chartDeriv_coord .X .t),Subtype.ext (chartDeriv_coord .y .t),Subtype.ext ?_⟩
  change genericCoords .t * chartDeriv .t (genericCoords .t)=genericCoords .t
  simp [chartDeriv_coord]

def amplitudeElement : Carrier :=
  let c := carrierAlgebra
  let v := genericCoords
  have h : v .X+2-v .y-2*v .t ∈ c := c.sub_mem (c.sub_mem (c.add_mem
    (coordinate_mem v genericRoot .X) (c.natCast_mem 2)) (coordinate_mem v genericRoot .y))
    (c.mul_mem (c.natCast_mem 2) (coordinate_mem v genericRoot .t))
  have hinv : (amplitudeDenominator (v .y) (v .t))⁻¹ ∈ c := by
    rw [← amplitude_pole_value v]
    exact pole_inverse_mem v genericRoot .amplitude
  ⟨chartAmplitude v genericRoot, by
    simpa only [chartAmplitude,div_eq_mul_inv,inv_pow,generatorValue,c,v] using
      c.mul_mem (c.mul_mem (c.pow_mem h 4) (c.pow_mem hinv 3)) (generator_mem v genericRoot .rootInv)⟩

theorem periodDerivs_apply (f : Carrier) (j : Fin 3) :
    ((periodDerivs j f : Carrier):F) =
      (![chartDeriv .X f.val,chartDeriv .y f.val,genericCoords .t * chartDeriv .t f.val] : Fin 3 → F) j := by
  fin_cases j <;> rfl

/-- Transport the actual two regular primitives through the inclusion of the
chart algebra into its field. Only the three derivatives and the coordinate
unit enter the certificate equation. -/
theorem carrier_certificate (check : Checks.ore4_check=true) (h : ChartRegular genericCoords)
    (hp : EulerAction.val (genericCoords .t) denominator≠0)
    (P : ClosedPeriod ℂ Carrier) (pt : P.t=parameterUnit)
    (dx : P.dx=periodDerivs 0) (dy : P.dy=periodDerivs 1) (dt : P.theta=periodDerivs 2) :
    type4_exact P amplitudeElement := by
  obtain ⟨bx,hx,by_,hy,eq⟩ := localized_certificate check h hp
  refine ⟨⟨bx,hx⟩,⟨by_,hy⟩,Subtype.ext ?_⟩
  rw [dx,dy,dt,pt]
  have iter (k : ℕ) :
      (((periodDerivs 2)^[k] amplitudeElement : Carrier) : F) =
        (fun g : F => genericCoords .t*chartDeriv .t g)^[k] (chartAmplitude genericCoords genericRoot) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change genericCoords .t * chartDeriv .t _ = _
      rw [ih]
  have pu (j : ℤ) : (((↑(parameterUnit^j) : Carrier):F)) = (↑(genericUnit^j):F) := by
    let m := Units.map carrierAlgebra.val.toMonoidHom
    have he : m parameterUnit = genericUnit := Units.ext rfl
    change ((m (parameterUnit^j) : Fˣ) : F) = _
    rw [map_zpow,he]
  have bxval : ((periodDerivs 0 ⟨bx,hx⟩ : Carrier) : F) = chartDeriv .X bx := rfl
  have byval : ((periodDerivs 1 ⟨by_,hy⟩ : Carrier) : F) = chartDeriv .y by_ := rfl
  simpa only [AddSubmonoidClass.coe_finsetSum,Subalgebra.coe_mul,SubringClass.coe_intCast,iter,pu,
    Subalgebra.coe_add,bxval,byval] using eq

end
end P10_A264947.Type4.RationalChart
