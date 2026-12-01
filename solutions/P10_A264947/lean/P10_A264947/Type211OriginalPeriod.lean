import P10_A264947.Type211QuadraticPeriod

namespace P10_A264947.Type211.Quadratic
open Grid QuadraticChart Hermite Mellin TorusComponents RegularSpectrum CompactEuler Finset
noncomputable section
variable {r : Fin 4 → ℝ}

/-- The original order-145 equation on the actual ordered-pair Haar
integral follows directly from the nine ordinary Hermite reductions. -/
theorem original_positive (T : Admissible.JointTorus r) :
    PositiveRec Checks.rec211 (component (fun i => (r i:ℂ)) 3) := by
  let C := jointChart T
  let H := jointOnChart T
  let P := fieldPeriod radicand_ne
  let Q := C.period T.regular radicand_ne (joint_parameter T)
  let D := liftDeriv radicand radicand_ne (Type4.RationalChart.parameterDeriv 2)
  obtain ⟨l,hl,hs⟩ := exists_simple_roots _ _ (T.regular 0)
  let p : PairPoint := (0,l 0,l 1)
  have hp : OnPair (fun i => (r i:ℂ)) p := ⟨hs 0,hs 1,hl.ne (by decide)⟩
  have reg := field_regular (C.domain.point ⟨p,hp⟩) _ (H.regular ⟨p,hp⟩)
  have hdt : dt P = (D : Cover radicand → Cover radicand) := funext (field_dt radicand_ne)
  have orig := ordinary_exactIn_from_chart P D v root (partial_coord radicand_ne .X) (partial_coord radicand_ne .y)
    (partial_coord radicand_ne .t)
    (liftDeriv_commute _ radicand_ne _ _ (Type4.RationalChart.partial_commute 2 0))
    (liftDeriv_commute _ radicand_ne _ _ (Type4.RationalChart.partial_commute 2 1)) reg
  let rows (k : ℕ) := operator211.differential.getD k []
  let coeff (k : Fin 10) := EulerAction.val (Q.t:C.domain.algebra) (rows k.val)
  have castval (cs : List ℤ) :
      ((EulerAction.val (Q.t:C.domain.algebra) cs : C.domain.algebra) : Cover radicand) =
        EulerAction.val (v .t) cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [EulerAction.val_cons,Subalgebra.coe_add,Subalgebra.coe_mul,SubringClass.coe_intCast,ih]
      rfl
  have he : Type4.Hermite.ExactIn C.domain.algebra P
      (∑ i : Fin 10, (coeff i).val*(dt P)^[i.val] H.amplitude.val) := by
    obtain ⟨a, ha, b, hb, eq⟩ := orig
    refine ⟨a,H.localization ha,b,H.localization hb,?_⟩
    have col (i : Fin 10) : (operatorCoeff i.val).eval v = EulerAction.val (v .t) (rows i.val) :=
      coefficientPoly_eval _ _
    have weight : H.amplitude.val = chartAmplitude v root := by
      rw [field_amplitude reg]
      rfl
    simpa only [coeff,castval,hdt,col,weight] using eq
  have real := C.ordinary_restrict T.regular radicand_ne (joint_parameter T) coeff H.amplitude he
  have closed : operator211.exactOn (jointPeriod T) H.amplitude := by
    apply operator211.exactOn_of_differential regroup211
    let term (i : ℕ) := EulerAction.val (Q.t:C.domain.algebra) (rows i)*(dt Q)^[i] H.amplitude
    change EulerAction.Exact Q (∑ i : Fin operator211.differential.length, term i.val)
    have len : operator211.differential.length = 10 := by native_decide
    rw [Fin.sum_univ_eq_sum_range term,len,← Fin.sum_univ_eq_sum_range term]
    exact real
  let M : OrbitModel operator211 (component (fun i => (r i:ℂ)) 3) :=
    ⟨C.domain.algebra,jointPeriod T,H.amplitude,joint_agrees T,closed⟩
  exact M.positive _ table211

end
end P10_A264947.Type211.Quadratic
