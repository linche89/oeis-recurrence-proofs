import P10_A264947.Type4ChartAlgebra
import P10_A264947.Type4RegularExact

/-! The two primitives for the actual compressed type-4 operator belong to
the finitely generated algebra of regular functions specified by the certificate. -/
namespace P10_A264947.Type4.Hermite
open Grid Finset Mellin EulerAction

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- To place all certificate functions in another algebra of regular functions,
it suffices to check these finite lists of coordinates and inverses. -/
theorem chartAlgebra_le (v : Axis → F) (s : F) (S : Subalgebra K F)
    (hv : ∀ i, v i ∈ S) (hs : s ∈ S) (hi : s⁻¹ ∈ S) (hp : ∀ j, ((poleExpr j).eval v)⁻¹ ∈ S) :
    chartAlgebra K v s ≤ S := by
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  cases i with
  | x => exact hv .X
  | y => exact hv .y
  | t => exact hv .t
  | root => exact hs
  | rootInv => exact hi
  | poleInv j => exact hp j

private theorem form_weights_mem (v : Axis → F) (s : F) (f : Form)
    (hd : (f.den.eval v)⁻¹ ∈ chartAlgebra K v s) :
    (f.den.eval v * poleProduct.eval v ^ f.pole)⁻¹ ∈ chartAlgebra K v s := by
  rw [mul_inv_rev, ← inv_pow]
  exact (chartAlgebra K v s).mul_mem ((chartAlgebra K v s).pow_mem (pole_inverse_mem v s .connectionPole) _) hd

private theorem form_mem (v : Axis → F) (s : F) (f : Form)
    (hd : (f.den.eval v)⁻¹ ∈ chartAlgebra K v s) : f.fraction.value v/s ∈ chartAlgebra K v s := by
  let S := chartAlgebra K v s
  change f.pack.eval v / (f.den.eval v * poleProduct.eval v ^ f.pole) / s ∈ S
  simp only [div_eq_mul_inv]
  exact S.mul_mem (S.mul_mem (expr_mem v s _) (form_weights_mem v s f hd)) (generator_mem v s .rootInv)

private theorem exact_primitive_mem (a : Fin 2) (v : Axis → F) (s : F) (f : Form)
    (hd : (f.den.eval v)⁻¹ ∈ chartAlgebra K v s) : exactPrimitive a f v s ∈ chartAlgebra K v s := by
  let S := chartAlgebra K v s
  apply S.sum_mem
  intro i _
  simp only [div_eq_mul_inv]
  exact S.mul_mem (S.mul_mem (expr_mem v s _) (form_weights_mem v s f hd))
    (S.mul_mem (S.mul_mem (expr_mem v s _) (pole_inverse_mem v s (.row a i))) (generator_mem v s .rootInv))

private theorem initial_x_mem (v : Axis → F) (s : F) : initialX v s ∈ chartAlgebra K v s := by
  let S := chartAlgebra K v s
  have hlead : (chartCoeff v 4)⁻¹ ∈ S := pole_inverse_mem v s .leading
  have hH : (amplitudeDenominator (v .y) (v .t))⁻¹ ∈ S := by
    rw [← amplitude_pole_value]; exact pole_inverse_mem v s .amplitude
  have amp := S.sub_mem (S.sub_mem (S.natCast_mem 2) (coordinate_mem v s .y))
    (S.mul_mem (S.natCast_mem 2) (coordinate_mem v s .t))
  have hpri : xPrimitive (v .X) (2-v .y-2*v .t) (chartCoeff v) ∈ S := by
    simp only [xPrimitive, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    apply S.sub_mem
    · exact S.add_mem (S.mul_mem (coordinate_mem v s .X) (S.mul_mem hlead (inv_nat_mem S 3)))
        (S.mul_mem (S.mul_mem (S.natCast_mem 4) amp) (S.mul_mem hlead (inv_nat_mem S 2)))
    · exact S.mul_mem (S.mul_mem (S.natCast_mem 5) (expr_mem v s (deltaCoeff 3)))
        (S.mul_mem (S.pow_mem hlead 2) (inv_nat_mem S 12))
  unfold initialX
  rw [div_eq_mul_inv, ← inv_pow]
  exact S.sub_mem (S.mul_mem (S.mul_mem hpri (generator_mem v s .root)) (S.pow_mem hH 3))
    (exact_primitive_mem 0 v s initialPrimitive (pole_inverse_mem v s .initial))

private theorem terminal_x_mem (v : Axis → F) (s : F) (k : Fin 6) :
    terminalPrimitiveX v s k ∈ chartAlgebra K v s := by
  let S := chartAlgebra K v s
  unfold terminalPrimitiveX
  simp only [div_eq_mul_inv]
  exact S.mul_mem (expr_mem v s _) (S.mul_mem
    (S.mul_mem (expr_mem v s _) (pole_inverse_mem v s (.row 0 (basisIndex k)))) (generator_mem v s .rootInv))

private theorem terminal_y_mem (v : Axis → F) (s : F) (k : Fin 6) :
    terminalPrimitiveY v s k ∈ chartAlgebra K v s := by
  let S := chartAlgebra K v s
  unfold terminalPrimitiveY
  rw [div_eq_mul_inv]
  exact S.mul_mem (expr_mem v s _) (S.mul_mem (S.pow_mem (coordinate_mem v s .X) _) (generator_mem v s .rootInv))

variable [CharZero K] [CharZero F] [Algebra ℚ F] [Algebra ℚ K] [IsScalarTower ℚ K F]

theorem regular_exact (check : Checks.ore4_check = true) (P : ClosedPeriod K F)
    (D : Derivation K F F) (v : Axis → F) (h : ChartRegular v)
    (hx : ∀ i, P.dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, P.dy (v i) = if i = Axis.y then 1 else 0)
    (hD : ∀ i, D (v i) = if i = Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cy : Function.Commute D P.dy)
    (hθ : ∀ f, P.theta f = (P.t : F)*D f) (ht : v .t = (P.t : F))
    (s : F) (hs : s^2 = delta.eval v) (hs0 : s ≠ 0)
    (pole : val (v .t) denominator ≠ 0) :
    ExactIn (chartAlgebra K v s) P (action P type4Q (chartAmplitude v s)) := by
  let S := chartAlgebra K v s
  have ht0 : v .t ≠ 0 := ht ▸ P.t.ne_zero
  have stable (a : F) (ha : a ∈ S) : D a ∈ S :=
    derivative_mem v s hs hs0 D (D.restrictScalars ℚ) (fun _ => rfl) .t hD ha
  have comm (d : Derivation K F F) (dc : d (P.t : F) = 0) (cd : Function.Commute D d) :
      Function.Commute P.theta d := by
    intro b
    simp only [hθ, Derivation.leibniz, smul_eq_mul, dc, mul_zero, add_zero, cd b]
  have htS : (P.t : F) ∈ S := ht ▸ coordinate_mem v s .t
  apply compressed_mem_exact check S P D _ v ht htS hθ (comm _ P.dx_t cx) (comm _ P.dy_t cy)
    (fun b hb => hθ b ▸ S.mul_mem htS (stable b hb)) (ht ▸ pole)
  · rw [← ht, ← compression_pole_value]; exact pole_inverse_mem v s .compression
  apply ordinary_mem_exact S P D stable cx cy _ (fun k => (reduced k).fraction.value v/s)
    (fun i => (operatorRow i).eval v)
  · exact ⟨_, initial_x_mem v s, _, form_mem v s _ (pole_inverse_mem v s .initial),
      initial_explicit P v h hx hy s hs hs0 ht0⟩
  · intro k
    exact ⟨_, S.sub_mem (exact_primitive_mem 1 v s _ (pole_inverse_mem v s (.reduced k.castSucc)))
      (exact_primitive_mem 0 v s _ (pole_inverse_mem v s (.primitive k))),
      _, form_mem v s _ (pole_inverse_mem v s (.primitive k)), step_explicit P D v h hx hy hD s hs hs0 ht0 k⟩
  · exact fun i => expr_mem v s _
  · exact fun i => operatorRow_constant v (P.dx.restrictScalars ℚ) .X (.inl rfl) hx i
  · exact fun i => operatorRow_constant v (P.dy.restrictScalars ℚ) .y (.inr rfl) hy i
  · have w (k : Fin 6) : (finalWeight (7+k.val)).eval v/finalDen.eval v ∈ S := by
      rw [div_eq_mul_inv]
      exact S.mul_mem (expr_mem v s _) (pole_inverse_mem v s .terminal)
    exact ⟨_, S.sum_mem fun i _ => S.mul_mem (w i) (terminal_x_mem v s i),
      _, S.neg_mem (S.sum_mem fun i _ => S.mul_mem (w i) (terminal_y_mem v s i)),
      terminal_explicit P v hx hy s hs hs0 h.terminal h.poles h.reducedDen⟩

/-- No cycle or integration functional is needed for this membership theorem.
The two ambient-field primitives are built exclusively from the listed
generators and can be evaluated on any chart where all of them are regular. -/
theorem regular_divergence (check : Checks.ore4_check = true)
    (Dx Dy D : Derivation K F F) (v : Axis → F) (h : ChartRegular v)
    (hx : ∀ i, Dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, Dy (v i) = if i = Axis.y then 1 else 0)
    (hD : ∀ i, D (v i) = if i = Axis.t then 1 else 0)
    (cx : Function.Commute D Dx) (cy : Function.Commute D Dy)
    (t : Fˣ) (ht : v .t = (t : F)) (s : F) (hs : s^2 = delta.eval v) (hs0 : s ≠ 0)
    (pole : val (v .t) denominator ≠ 0) :
    ∃ bx ∈ chartAlgebra K v s, ∃ by_ ∈ chartAlgebra K v s,
      (∑ j : Fin 6, ∑ k : Fin type4Q.length, (((type4Q.getD k []).getD (5-j.val) 0 : ℤ) : F) *
        (((t ^ ((5-j.val : ℕ) : ℤ) : Fˣ) : F) *
          ((fun g : F => (t : F)*D g)^[k.val]) (chartAmplitude v s))) = Dx bx + Dy by_ := by
  let P : ClosedPeriod K F := {
    t := t, dx := Dx, dy := Dy, theta := (t : F) • D
    dx_t := by rw [← ht, hx]; rfl
    dy_t := by rw [← ht, hy]; rfl
    theta_t := by
      change (t : F) * D (t : F) = (t : F)
      simp [← ht, hD]
    integrate := 0
    stokes_x := fun _ => rfl
    stokes_y := fun _ => rfl
    stokes_theta := fun _ => rfl }
  have he := regular_exact check P D v h hx hy hD cx cy (fun _ => rfl) ht s hs hs0 pole
  rw [forward_action] at he
  exact he

end P10_A264947.Type4.Hermite
