import P10_A264947.Type22RegularAlgebra
import P10_A264947.Type4RegularExact

/-! Both physical primitives of the ordinary order-six type-22 telescoper
belong to the algebra localized at the finite chart and Hermite pole list. -/
namespace P10_A264947.Type22.Hermite
open Grid Mellin EulerAction Finset
open scoped Type211.Hermite

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem den_mem (v : Axis → F) (s : F) (f : Form)
    (hd : (f.den.eval v)⁻¹ ∈ chartSubalgebra K v s) :
    (f.den.eval v*poleProduct.eval v^f.pole)⁻¹ ∈ chartSubalgebra K v s := by
  rw [mul_inv_rev,← inv_pow]
  exact (chartSubalgebra K v s).mul_mem ((chartSubalgebra K v s).pow_mem
    (Elliptic.inverse_mem poleExpr v s .connectionPole) _) hd

private theorem form_mem (v : Axis → F) (s : F) (f : Form)
    (hd : (f.den.eval v)⁻¹ ∈ chartSubalgebra K v s) :
    f.value v/s ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  simp only [Form.value,div_eq_mul_inv]
  exact S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (den_mem v s f hd))
    (Elliptic.generator_mem poleExpr v s .rootInv)

private theorem primitiveDen_mem (v : Axis → F) (s : F) (a : Fin 2) :
    ((primitiveDen a).eval v)⁻¹ ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  change (((scale a).eval v*poleProduct.eval v)*v .y)⁻¹ ∈ S
  rw [mul_inv_rev,mul_inv_rev]
  exact S.mul_mem (Elliptic.inverse_mem poleExpr v s .transverse)
    (S.mul_mem (Elliptic.inverse_mem poleExpr v s .connectionPole) (Elliptic.inverse_mem poleExpr v s (.scale a)))

private theorem primitive_mem (v : Axis → F) (s : F) (a : Fin 2) (f : Form)
    (hd : (f.den.eval v)⁻¹ ∈ chartSubalgebra K v s) :
    exactPrimitive a f v s ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  apply S.sum_mem
  intro i _
  simp only [div_eq_mul_inv]
  exact S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (den_mem v s f hd))
    (S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (primitiveDen_mem v s a))
      (Elliptic.generator_mem poleExpr v s .rootInv))

private theorem amplitude_coeff_mem (v : Axis → F) (s : F) (j : ℕ) :
    (coeff (5+j)).eval v/ampDen.eval v ∈ chartSubalgebra K v s := by
  rw [div_eq_mul_inv]
  exact (chartSubalgebra K v s).mul_mem (Elliptic.expr_mem poleExpr v s _) (Elliptic.inverse_mem poleExpr v s .amplitude)

private theorem quartic_primitive_mem (v : Axis → F) (s : F) :
    Type211.primitive (v .X) (fun j => (coeff j).eval v) (fun j => (coeff (5+j)).eval v/ampDen.eval v)*s
      ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  have hl : ((coeff 4).eval v)⁻¹∈S := Elliptic.inverse_mem poleExpr v s .leading
  have hd : (coeff 3).eval v∈S := Elliptic.expr_mem poleExpr v s _
  have hm (j : ℕ) : (coeff (5+j)).eval v*(ampDen.eval v)⁻¹∈S := by
    simpa only [div_eq_mul_inv] using amplitude_coeff_mem (K:=K) v s j
  apply S.mul_mem _ (Elliptic.generator_mem poleExpr v s .root)
  simp only [Type211.primitive,div_eq_mul_inv,mul_inv_rev,← inv_pow]
  exact S.add_mem (S.mul_mem (hm 3) (S.mul_mem hl (Elliptic.inverse_nat_mem S 2)))
    (S.mul_mem (hm 4) (S.sub_mem
      (S.mul_mem (Elliptic.coordinate_mem poleExpr v s .X) (S.mul_mem hl (Elliptic.inverse_nat_mem S 3)))
      (S.mul_mem (S.mul_mem (S.natCast_mem 5) hd)
        (S.mul_mem (S.pow_mem hl 2) (Elliptic.inverse_nat_mem S 12)))))

private theorem terminal_mem (v : Axis → F) (s : F) (j : Fin 6) :
    terminalScalar v j∈chartSubalgebra K v s ∧ terminalX v s j∈chartSubalgebra K v s ∧
      terminalY v s j∈chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  have p := S.pow_mem (Elliptic.coordinate_mem poleExpr v s .y) (basisPower j)
  have hs := Elliptic.generator_mem (K:=K) poleExpr v s .rootInv
  simp only [terminalScalar,terminalX,terminalY,div_eq_mul_inv]
  exact ⟨S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (Elliptic.expr_mem poleExpr v s _))
      (Elliptic.inverse_mem poleExpr v s (.relation j)),
    S.neg_mem (S.mul_mem p (S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (primitiveDen_mem v s 0)) hs)),
    S.mul_mem p (S.mul_mem (S.pow_mem (Elliptic.coordinate_mem poleExpr v s .X) _) hs)⟩

theorem chartAmplitude_mem (v : Axis → F) (s : F) : chartAmplitude v s ∈ chartSubalgebra K v s := by
  let S := chartSubalgebra K v s
  simp only [chartAmplitude,div_eq_mul_inv]
  exact S.mul_mem (S.mul_mem (Elliptic.expr_mem poleExpr v s _) (Elliptic.inverse_mem poleExpr v s .amplitude))
    (Elliptic.generator_mem poleExpr v s .rootInv)

variable [CharZero F] [Algebra ℚ K] [Algebra ℚ F] [IsScalarTower ℚ K F]

theorem ordinary_exactIn (P : ClosedPeriod K F) (D : Derivation K F F) (v : Axis → F) (s : F)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hz : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cz : Function.Commute D P.dy) (h : ChartRegular v s) :
    Type4.Hermite.ExactIn (chartSubalgebra K v s) P
      (∑ k : Fin 7, (operatorCoeff k.val).eval v*D^[k.val] (chartAmplitude v s)) := by
  let S := chartSubalgebra K v s
  have stable (f : F) (hf : f∈S) : D f∈S :=
    Elliptic.derivative_mem poleExpr v s delta (1:K) one_ne_zero
      (by rw [map_one,one_mul,h.root]) h.root_ne D .t ht hf
  apply Type4.Hermite.ordinary_mem_exact_of_order 6 S P D stable cx cz _
    (fun k => (reducedForm k).value v/s) (fun k => (operatorCoeff k).eval v)
  · let M := Type211.primitive (v .X) (fun j => (coeff j).eval v)
      (fun j => (coeff (5+j)).eval v/ampDen.eval v)*s
    have amp := amplitude_exact v s (P.dx.restrictScalars ℚ) hx h.root h.root_ne h.leading
    change chartAmplitude v s=_+P.dx M at amp
    have ini := initial_explicit P v s hx hz h.toRegular h.leading h.amplitude
    have hb := Elliptic.inverse_mem (K:=K) poleExpr v s .initial
    refine ⟨M-exactPrimitive 0 binit v s,S.sub_mem (quartic_primitive_mem v s) (primitive_mem v s 0 binit hb),
      _,form_mem v s binit hb,?_⟩
    rw [map_sub,amp]
    rw [map_neg] at ini
    linear_combination ini
  · intro k
    let b := reductionPrimitive k.val
    have hb := Elliptic.inverse_mem (K:=K) poleExpr v s (.primitive k)
    exact ⟨_,S.sub_mem (primitive_mem v s 1 _ (Elliptic.inverse_mem poleExpr v s (.reduced k.castSucc)))
      (primitive_mem v s 0 b hb),_,form_mem v s b hb,step_explicit P v s D hx hz ht h.toRegular k (all_steps k)⟩
  · exact fun k => Elliptic.expr_mem poleExpr v s _
  · exact operator_constant v P.dx .X (Or.inl rfl) hx
  · exact operator_constant v P.dy .y (Or.inr rfl) hz
  · exact ⟨_,S.neg_mem (S.sum_mem fun j _ => S.mul_mem (terminal_mem v s j).1 (terminal_mem v s j).2.1),
      _,S.neg_mem (S.sum_mem fun j _ => S.mul_mem (terminal_mem v s j).1 (terminal_mem v s j).2.2),
      terminal_explicit P v s hx hz h.toRegular h.terminal h.relation⟩

end P10_A264947.Type22.Hermite
