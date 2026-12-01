import P10_A264947.Type211RegularAlgebra

/-! Both primitives of the full ordinary type-211 operator lie in the
localization at the finite list of archived chart and Hermite poles. -/
namespace P10_A264947.Type211.Hermite
open Grid Connection Mellin EulerAction Finset

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem formDen_mem (v : Axis → F) (s : F) (f : Form)
    (hd : (f.den.eval v)⁻¹ ∈ chartSubalgebra K v s) :
    (f.den.eval v*poleProduct.eval v^f.pole)⁻¹ ∈ chartSubalgebra K v s := by
  rw [mul_inv_rev, ← inv_pow]
  exact (chartSubalgebra K v s).mul_mem ((chartSubalgebra K v s).pow_mem
    (Elliptic.inverse_mem poleExpr v s .connectionPole) _) hd

private theorem form_mem (v : Axis → F) (s : F) (f : Form)
    (hd : (f.den.eval v)⁻¹ ∈ chartSubalgebra K v s) :
    f.value v/s ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  simp only [Form.value,div_eq_mul_inv]
  exact S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (formDen_mem v s f hd))
    (Elliptic.generator_mem poleExpr v s .rootInv)

private theorem connDen_mem (v : Axis → F) (s : F) (a : Fin 2) :
    ((denominator a).eval v)⁻¹ ∈ chartSubalgebra K v s := by
  change ((scale a).eval v*poleProduct.eval v)⁻¹ ∈ _
  rw [mul_inv_rev]
  exact (chartSubalgebra K v s).mul_mem (Elliptic.inverse_mem poleExpr v s .connectionPole)
    (Elliptic.inverse_mem poleExpr v s (.scale a))

private theorem primitive_mem (v : Axis → F) (s : F) (a : Fin 2) (f : Form)
    (hd : (f.den.eval v)⁻¹ ∈ chartSubalgebra K v s) :
    exactPrimitive a f v s ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  apply S.sum_mem
  intro i _
  simp only [div_eq_mul_inv]
  exact S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (formDen_mem v s f hd))
    (S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (connDen_mem v s a))
      (Elliptic.generator_mem poleExpr v s .rootInv))

private theorem chartCoeff_mem (v : Axis → F) (s : F) (j : ℕ) :
    chartAt (-3*v .t) (v .y) j ∈ chartSubalgebra K v s := by
  rw [← chartCoeff_eval v j]
  exact Elliptic.expr_mem poleExpr v s _

private theorem ampCoeff_mem (v : Axis → F) (s : F) (j : ℕ) :
    amplitudeCoeff (-3*v .t) (v .y) j ∈ chartSubalgebra K v s := by
  have hd := Elliptic.inverse_mem (K:=K) poleExpr v s .amplitude
  change ((chartCoeff 10).eval v)⁻¹ ∈ _ at hd
  rw [chartCoeff_eval] at hd
  unfold amplitudeCoeff
  rw [div_eq_mul_inv]
  exact (chartSubalgebra K v s).mul_mem (chartCoeff_mem v s _) hd

private theorem quartic_primitive_mem (v : Axis → F) (s : F) :
    Type211.primitive (v .X) (discCoeff (-3*v .t) (v .y)) (amplitudeCoeff (-3*v .t) (v .y))*s
      ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  have hl := Elliptic.inverse_mem (K:=K) poleExpr v s .leading
  change ((chartCoeff 4).eval v)⁻¹ ∈ _ at hl
  rw [chartCoeff_eval] at hl
  apply S.mul_mem _ (Elliptic.generator_mem poleExpr v s .root)
  simp only [Type211.primitive,div_eq_mul_inv,mul_inv_rev,← inv_pow]
  exact S.add_mem (S.mul_mem (ampCoeff_mem v s 3) (S.mul_mem hl (Elliptic.inverse_nat_mem S 2)))
    (S.mul_mem (ampCoeff_mem v s 4) (S.sub_mem
      (S.mul_mem (Elliptic.coordinate_mem poleExpr v s .X) (S.mul_mem hl (Elliptic.inverse_nat_mem S 3)))
      (S.mul_mem (S.mul_mem (S.natCast_mem 5) (chartCoeff_mem v s 3))
        (S.mul_mem (S.pow_mem hl 2) (Elliptic.inverse_nat_mem S 12)))))

private theorem terminal_mem (v : Axis → F) (s : F) (j : Fin 6) :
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
theorem chartAmplitude_mem (v : Axis → F) (s : F) (h : ChartRegular v s) :
    chartAmplitude v s ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  rw [chartAmplitude,normalized_spectral_weight _ _ _ h.r h.z h.amplitude h.jacobian
    h.discriminant_num h.discriminant_den h.b1 h.br h.br_den,div_eq_mul_inv]
  apply S.mul_mem _ (Elliptic.generator_mem poleExpr v s .rootInv)
  unfold amplitude quartic
  have x := Elliptic.coordinate_mem (K:=K) poleExpr v s .X
  exact S.add_mem (ampCoeff_mem v s _) (S.mul_mem x (S.add_mem (ampCoeff_mem v s _)
    (S.mul_mem x (S.add_mem (ampCoeff_mem v s _) (S.mul_mem x (S.add_mem (ampCoeff_mem v s _)
      (S.mul_mem x (ampCoeff_mem v s _))))))))

theorem ordinary_exactIn (P : ClosedPeriod K F) (D : Derivation K F F) (v : Axis → F) (s : F)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cz : Function.Commute D P.dy) (h : ChartRegular v s) :
    Type4.Hermite.ExactIn (chartSubalgebra K v s) P
      (∑ k : Fin 10, (operatorCoeff k.val).eval v * D^[k.val] (chartAmplitude v s)) := by
  let S := chartSubalgebra K v s
  have stable (p : F) (hp : p∈S) : D p∈S :=
    Elliptic.derivative_mem poleExpr v s Connection.delta 1 one_ne_zero
      (by rw [map_one,one_mul,delta_eval]; exact h.root) h.root_ne D .t ht hp
  apply Type4.Hermite.ordinary_mem_exact_of_order 9 S P D stable cx cz _ (fun k => (reducedForm k).value v/s)
    (fun k => (operatorCoeff k.val).eval v)
  · let M := Type211.primitive (v .X) (discCoeff (-3*v .t) (v .y)) (amplitudeCoeff (-3*v .t) (v .y))*s
    have hi := Elliptic.inverse_mem (K:=K) poleExpr v s .initial
    have hD := pole_ne v s h .leading
    change (chartCoeff 4).eval v≠0 at hD
    rw [chartCoeff_eval] at hD
    have he := initial_explicit P v s hx hz h.toRegular hD h.amplitude
    have h3 : P.dx (3:F)=0 := by simpa only [Nat.cast_ofNat] using P.dx.map_natCast 3
    have hrx : P.dx (-3*v .t)=0 := by simp [Derivation.leibniz,h3,hx]
    have ha := spectral_amplitude_exact (v .X) (-3*v .t) (v .y) s (P.dx.restrictScalars ℚ)
      (by change P.dx (v .X)=1; simp [hx]) hrx (by change P.dx (v .y)=0; simp [hx])
      h.root h.root_ne h.r h.z h.amplitude h.jacobian h.discriminant_num
      h.discriminant_den h.b1 h.br h.br_den
    change chartAmplitude v s = _ + P.dx M at ha
    refine ⟨M-exactPrimitive 0 binit v s,S.sub_mem (quartic_primitive_mem v s) (primitive_mem v s 0 binit hi),
      binit.value v/s,form_mem v s binit hi,?_⟩
    rw [ha,map_sub]
    rw [map_neg] at he
    linear_combination he
  · intro k
    let b := reductionPrimitive k.val
    have hb := Elliptic.inverse_mem (K:=K) poleExpr v s (.primitive k)
    exact ⟨_,S.sub_mem (primitive_mem v s 1 _ (Elliptic.inverse_mem poleExpr v s (.reduced k.castSucc)))
      (primitive_mem v s 0 b hb),_,form_mem v s b hb,
      step_explicit P v s D hx hz ht h.toRegular k (all_steps k)⟩
  · exact fun k => Elliptic.expr_mem poleExpr v s _
  · exact operator_constant v P.dx .X (Or.inl rfl) hx
  · exact operator_constant v P.dy .y (Or.inr rfl) hz
  · exact ⟨_,S.neg_mem (S.sum_mem fun j _ => S.mul_mem (terminal_mem v s j).1 (terminal_mem v s j).2.1),
      _,S.neg_mem (S.sum_mem fun j _ => S.mul_mem (terminal_mem v s j).1 (terminal_mem v s j).2.2),
      terminal_explicit P v s hx hz h.toRegular h.terminal h.relation⟩

end P10_A264947.Type211.Hermite
