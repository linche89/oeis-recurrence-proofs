import P10_A264947.Type31RegularAlgebra

/-! Both primitives of the full ordinary type-31 operator lie in the
localization at the finite list of archived chart and Hermite poles. -/
namespace P10_A264947.Type31.Hermite
open Grid Type211.Hermite Mellin EulerAction Finset

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem formDen_mem (v : Axis → F) (s : F) (f : Form)
    (hd : (f.den.eval v)⁻¹ ∈ chartSubalgebra K v s) :
    (f.den.eval v*model.pole.eval v^f.pole)⁻¹ ∈ chartSubalgebra K v s := by
  rw [mul_inv_rev, ← inv_pow]
  exact (chartSubalgebra K v s).mul_mem ((chartSubalgebra K v s).pow_mem
    (Elliptic.inverse_mem poleExpr v s .connectionPole) _) hd

private theorem form_mem (v : Axis → F) (s : F) (f : Form)
    (hd : (f.den.eval v)⁻¹ ∈ chartSubalgebra K v s) :
    model.value f v/s ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  simp only [Elliptic.Connection.value,div_eq_mul_inv]
  exact S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (formDen_mem v s f hd))
    (Elliptic.generator_mem poleExpr v s .rootInv)

private theorem connDen_mem (v : Axis → F) (s : F) (a : Fin 2) :
    ((model.den a).eval v)⁻¹ ∈ chartSubalgebra K v s := by
  change ((model.scale a).eval v*model.pole.eval v)⁻¹ ∈ _
  rw [mul_inv_rev]
  exact (chartSubalgebra K v s).mul_mem (Elliptic.inverse_mem poleExpr v s .connectionPole)
    (Elliptic.inverse_mem poleExpr v s (.scale a))

private theorem primitive_mem (v : Axis → F) (s : F) (a : Fin 2) (f : Form)
    (hd : (f.den.eval v)⁻¹ ∈ chartSubalgebra K v s) :
    model.exactPrimitive a f v s ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  apply S.sum_mem
  intro i _
  simp only [div_eq_mul_inv]
  exact S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (formDen_mem v s f hd))
    (S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (connDen_mem v s a))
      (Elliptic.generator_mem poleExpr v s .rootInv))

private theorem ampCoeff_mem (v : Axis → F) (s : F) (j : ℕ) :
    ampCoeff v j ∈ chartSubalgebra K v s := by
  rw [ampCoeff,div_eq_mul_inv]
  exact (chartSubalgebra K v s).mul_mem (Elliptic.expr_mem poleExpr v s _) (Elliptic.inverse_mem poleExpr v s .amplitude)

private theorem quartic_primitive_mem (v : Axis → F) (s : F) :
    Type211.primitive (v .X) (discCoeff v) (ampCoeff v)*s ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  have hl : (discCoeff v 4)⁻¹∈S := by
    rw [discCoeff,inv_div,div_eq_mul_inv]
    exact S.mul_mem (S.natCast_mem 16) (Elliptic.inverse_mem poleExpr v s .leading)
  have hd : discCoeff v 3∈S := by
    rw [discCoeff,div_eq_mul_inv]
    exact S.mul_mem (Elliptic.expr_mem poleExpr v s _) (Elliptic.inverse_nat_mem S 16)
  apply S.mul_mem _ (Elliptic.generator_mem poleExpr v s .root)
  simp only [Type211.primitive,div_eq_mul_inv,mul_inv_rev,← inv_pow]
  exact S.add_mem (S.mul_mem (ampCoeff_mem v s 3) (S.mul_mem hl (Elliptic.inverse_nat_mem S 2)))
    (S.mul_mem (ampCoeff_mem v s 4) (S.sub_mem
      (S.mul_mem (Elliptic.coordinate_mem poleExpr v s .X) (S.mul_mem hl (Elliptic.inverse_nat_mem S 3)))
      (S.mul_mem (S.mul_mem (S.natCast_mem 5) hd)
        (S.mul_mem (S.pow_mem hl 2) (Elliptic.inverse_nat_mem S 12)))))

private theorem terminal_mem (v : Axis → F) (s : F) (j : Fin 9) :
    terminalScalar v j ∈ chartSubalgebra K v s ∧ terminalX v s j ∈ chartSubalgebra K v s ∧
    terminalY v s j ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  have p := S.pow_mem (Elliptic.coordinate_mem poleExpr v s .y) (basisPower j)
  have hs := Elliptic.generator_mem (K:=K) poleExpr v s .rootInv
  simp only [terminalScalar,terminalX,terminalY,div_eq_mul_inv]
  exact ⟨S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (Elliptic.expr_mem poleExpr v s _))
      (Elliptic.inverse_mem poleExpr v s (.relation j)),
    S.neg_mem (S.mul_mem p (S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (connDen_mem v s 0)) hs)),
    S.mul_mem p (S.mul_mem (S.pow_mem (Elliptic.coordinate_mem poleExpr v s .X) _) hs)⟩

variable [CharZero F] [Algebra ℚ K] [Algebra ℚ F] [IsScalarTower ℚ K F]

omit [Algebra ℚ K] [Algebra ℚ F] [IsScalarTower ℚ K F] in
theorem chartAmplitude_mem (v : Axis → F) (s : F) :
    chartAmplitude v s ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  rw [chartAmplitude,amplitude_value,div_eq_mul_inv,div_eq_mul_inv]
  exact S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (Elliptic.inverse_mem poleExpr v s .amplitude))
    (Elliptic.generator_mem poleExpr v s .rootInv)

theorem ordinary_exactIn (P : ClosedPeriod K F) (D : Derivation K F F) (v : Axis → F) (s : F)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cz : Function.Commute D P.dy) (h : ChartRegular v s) :
    Type4.Hermite.ExactIn (chartSubalgebra K v s) P
      (∑ k : Fin 17, (operatorCoeff k.val).eval v * D^[k.val] (chartAmplitude v s)) := by
  let S := chartSubalgebra K v s
  have stable (p : F) (hp : p∈S) : D p∈S :=
    Elliptic.derivative_mem poleExpr v s model.delta (16:K) (by
      have h16 : (16:F)≠0 := by norm_num
      intro h
      apply h16
      simpa only [map_ofNat,map_zero] using congrArg (algebraMap K F) h)
      (by rw [map_ofNat,h.root,disc_spec]) h.root_ne D .t ht hp
  apply Type4.Hermite.ordinary_mem_exact_of_order 16 S P D stable cx cz _
    (fun k => model.value (reducedForm k) v/s) (fun k => (operatorCoeff k.val).eval v)
  · have hi := Elliptic.inverse_mem (K:=K) poleExpr v s .initial
    exact ⟨_,S.sub_mem (quartic_primitive_mem v s) (primitive_mem v s 0 binit hi),
      _,form_mem v s binit hi,initial_explicit P v s hx hz h.toRegular h.leading h.amplitude h.r h.t⟩
  · intro k
    let b := primitiveForm k.val
    have hb := Elliptic.inverse_mem (K:=K) poleExpr v s (.primitive k)
    exact ⟨_,S.sub_mem (primitive_mem v s 1 _ (Elliptic.inverse_mem poleExpr v s (.reduced k.castSucc)))
      (primitive_mem v s 0 b hb),_,form_mem v s b hb,
      step_explicit P D v s hx hz ht h.toRegular k (all_steps k)⟩
  · exact fun k => Elliptic.expr_mem poleExpr v s _
  · exact operator_constant v P.dx .X (Or.inl rfl) hx
  · exact operator_constant v P.dy .y (Or.inr rfl) hz
  · exact ⟨_,S.neg_mem (S.sum_mem fun j _ => S.mul_mem (terminal_mem v s j).1 (terminal_mem v s j).2.1),
      _,S.neg_mem (S.sum_mem fun j _ => S.mul_mem (terminal_mem v s j).1 (terminal_mem v s j).2.2),
      terminal_explicit P v s hx hz h.toRegular h.terminal h.relation⟩

end P10_A264947.Type31.Hermite
