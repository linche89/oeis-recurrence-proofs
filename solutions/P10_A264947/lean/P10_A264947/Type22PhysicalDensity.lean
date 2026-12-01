import P10_A264947.Type22PhysicalTangents

namespace P10_A264947.Type22.Physical
open RegularSpectrum RowSpectrum TracePullback Type211 Type22Chart Matrix Finset
noncomputable section
variable {r : Fin 4 → ℂ}

/-- The three closed one-forms used in Stokes pull back to the angular matrix
of the symmetric sum and product coordinates on the actual ordered pair. -/
theorem forms_matrix (T : Torus r) (p : PairPoint) (hp : OnPair r p) :
    let w := torusWeights r p.1
    let s := p.2.1+p.2.2
    let z := p.2.1*p.2.2
    formMatrix (forms T) p = logJac s z * sheetTangents w s z := by
  let w := torusWeights r p.1
  let s := p.2.1+p.2.2
  let z := p.2.1*p.2.2
  have hs : s≠0 := sum_ne T p hp
  have hz : z≠0 := product_ne p hp
  change formMatrix (forms T) p = logJac s z * sheetTangents w s z
  ext a k
  let ds := Type4.rootSpeed w p.2.1 k + Type4.rootSpeed w p.2.2 k
  let dp := Type4.rootSpeed w p.2.1 k * p.2.2 + p.2.1*Type4.rootSpeed w p.2.2 k
  obtain ⟨pvel,svel⟩ := sheet_velocities T p hp k
  change productDerivative w z k = dp at pvel
  change sumDerivative w z k = ds at svel
  let dx := (e1Velocity k w*s-e1 w*sumDerivative w z k)/s^2
  change _ = ∑ j : Fin 3, logJac s z a j * sheetTangents w s z j k
  rw [Fin.sum_univ_three]
  fin_cases a
  · change ((xJet T).partials k).val p=_
    rw [← (xJet T).first_eq]
    change (xJet T).first.d k p = 1*dx+0*sumDerivative w z k+0*productDerivative w z k
    simp only [one_mul,zero_mul,add_zero,dx,svel]
    dsimp only [xJet,invSumJet,sumJet,PairSecond.mul,PairSecond.add,PairSecond.inv,
      PairSecond.left,PairSecond.right,PairFirst.mul,PairFirst.add,PairFirst.inv,
      PairFirst.left,PairFirst.right,rootSecond,rootFirst]
    rw [elementaryA_val,elementaryA_d]
    change e1Velocity k w*s⁻¹+e1 w*(-ds/s^2) = _
    field_simp [hs] <;> ring
  · change ((yJet T).partials k).val p=_
    rw [← (yJet T).first_eq]
    change (yJet T).first.d k p = 0*dx+(2*s/z)*sumDerivative w z k+(-s^2/z^2)*productDerivative w z k
    simp only [zero_mul,zero_add,pvel,svel]
    change (ds*s+s*ds)*z⁻¹+(s*s)*(-dp/z^2)=_
    field_simp [hz] <;> ring
  · change (((tJet T).partials k).val p)*((tJet T).first.val p)⁻¹=_
    rw [← (tJet T).first_eq]
    change (tJet T).first.d k p*((tJet T).first.val p)⁻¹ =
      0*dx+0*sumDerivative w z k+(-2/z)*productDerivative w z k
    simp only [zero_mul,zero_add,pvel]
    change ((-dp/z^2)*z⁻¹+z⁻¹*(-dp/z^2))*(z⁻¹*z⁻¹)⁻¹=_
    field_simp [hz] <;> ring

theorem density_eq (T : Torus r) (p : PairPoint) (hp : OnPair r p) :
    (formMatrix (forms T) p).det = angularDensity (torusWeights r p.1) (p.2.1+p.2.2) (p.2.1*p.2.2) :=
  congrArg Matrix.det (forms_matrix T p hp)

end
end P10_A264947.Type22.Physical
