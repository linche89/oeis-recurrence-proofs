import P10_A264947.Type31HermiteInitial
import P10_A264947.EllipticHermiteDerivative

namespace P10_A264947.Type31.Hermite
open Grid Type211.Hermite Mellin EulerAction

private def supported (f : Form) : Prop := (∀ i, (f.coeffs i).bound .X=0) ∧ f.den.bound .X=0 ∧
  (f.den.differentiate .y).tidy.normZero=true
private instance (f : Form) : Decidable (supported f) := by unfold supported; infer_instance
private theorem supports : supported binit ∧ model.pole.bound .X=0 ∧
    (∀ k : Fin 17, supported (reducedForm k.val)) ∧
    (∀ k : Fin 16, supported (primitiveForm k.val)) := by native_decide

variable {R : Type*} [Field R]

structure Regular (v : Axis → R) (s : R) : Prop where
  root : s^2=discriminant v
  root_ne : s≠0
  G : model.pole.eval v≠0
  W : (model.scale 0).eval v≠0
  initial_den : binit.den.eval v≠0
  fden : ∀ k : Fin 17, (reducedForm k.val).den.eval v≠0
  bden : ∀ k : Fin 16, (primitiveForm k.val).den.eval v≠0

variable {K : Type*} [Field K] [CharZero R] [Algebra ℚ K] [Algebra K R]
  [Algebra ℚ R] [IsScalarTower ℚ K R]

private theorem transverse (P : ClosedPeriod K R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hr : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (reg : Regular v s) (f : Form) (h : supported f) (hd : f.den.eval v≠0) :
    P.dy (model.value f v/s) = model.transverse f v/s + P.dx (model.exactPrimitive 0 f v s) := by
  have hz := Elliptic.Connection.checked_zero _ h.2.2 v
  rw [← Expr.deriv_eval (P.dy.restrictScalars ℚ) v .y hr] at hz
  exact model.transverse_derivative model_checks f v (P.dx.restrictScalars ℚ)
    (P.dy.restrictScalars ℚ) hx hr s 16 (by rw [reg.root,disc_spec]; norm_num) (by norm_num)
    reg.root_ne reg.W reg.G hd
    (fun i => Type4.x_constant v (P.dx.restrictScalars ℚ) hx _ (h.1 i))
    (Type4.x_constant v (P.dx.restrictScalars ℚ) hx _ h.2.1)
    (Type4.x_constant v (P.dx.restrictScalars ℚ) hx _ supports.2.1) hz

theorem initial_explicit (P : ClosedPeriod K R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hr : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0) (reg : Regular v s)
    (h4 : (coef 1 4).eval v≠0) (hH : ampDen.eval v≠0) (hrv : v .y≠0) (htv : v .t≠0) :
    spectralWeight v/s-model.value (reducedForm 0) v/s =
      P.dx (Type211.primitive (v .X) (discCoeff v) (ampCoeff v)*s-model.exactPrimitive 0 binit v s)+
      P.dy (model.value binit v/s) := by
  have he := initial_reduction v (reg.fden 0) reg.initial_den reg.W reg.G h4 hH
  have ht := transverse P v s hx hr reg binit supports.1 reg.initial_den
  let M := Type211.primitive (v .X) (discCoeff v) (ampCoeff v)*s
  have ha := spectral_amplitude_exact v s (P.dx.restrictScalars ℚ) hx reg.root reg.root_ne hrv htv
  change spectralWeight v/s = _ + P.dx M at ha
  change _ = P.dx (M-model.exactPrimitive 0 binit v s)+P.dy (model.value binit v/s)
  rw [ha,he,add_div,map_sub,ht]
  ring

theorem initial_exact (P : ClosedPeriod K R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hr : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0) (reg : Regular v s)
    (h4 : (coef 1 4).eval v≠0) (hH : ampDen.eval v≠0) (hrv : v .y≠0) (htv : v .t≠0) :
    Exact P (spectralWeight v/s-model.value (reducedForm 0) v/s) :=
  ⟨_,_,initial_explicit P v s hx hr reg h4 hH hrv htv⟩

theorem step_explicit (P : ClosedPeriod K R) (D : Derivation K R R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hr : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0) (reg : Regular v s)
    (k : Fin 16) (hc : stepChecks k.val=true) :
    D (model.value (reducedForm k.val) v/s) - model.value (reducedForm (k.val+1)) v/s =
      P.dx (model.exactPrimitive 1 (reducedForm k.val) v s-model.exactPrimitive 0 (primitiveForm k.val) v s)+
      P.dy (model.value (primitiveForm k.val) v/s) := by
  let f := reducedForm k.val
  let b := primitiveForm k.val
  have hs := supports.2.2.1 (⟨k.val,by omega⟩ : Fin 17)
  have hD := model.ordinary_derivative model_checks f v (P.dx.restrictScalars ℚ) (D.restrictScalars ℚ)
    hx ht s 16 (by rw [reg.root,disc_spec]; norm_num) (by norm_num) reg.root_ne reg.W reg.G
    (reg.fden ⟨k.val,by omega⟩) (fun i => Type4.x_constant v (P.dx.restrictScalars ℚ) hx _ (hs.1 i))
    (Type4.x_constant v (P.dx.restrictScalars ℚ) hx _ hs.2.1)
    (Type4.x_constant v (P.dx.restrictScalars ℚ) hx _ supports.2.1)
  change D (model.value f v/s) = model.ordinary f v/s + P.dx (model.exactPrimitive 1 f v s) at hD
  have hz := transverse P v s hx hr reg b (supports.2.2.2 k) (reg.bden k)
  have he := reduction_of_check v k.val hc reg.W reg.G (reg.fden ⟨k.val,by omega⟩)
    (reg.fden ⟨k.val+1,by omega⟩) (reg.bden k)
  change _ = P.dx (model.exactPrimitive 1 f v s-model.exactPrimitive 0 b v s)+P.dy (model.value b v/s)
  change D (model.value f v/s)-_ = _
  rw [hD,hz,map_sub]
  change model.ordinary (reducedForm k.val) v / s + _ - _ = _
  rw [he,add_div]
  dsimp only [b]
  ring

theorem step_exact (P : ClosedPeriod K R) (D : Derivation K R R) (v : Axis → R) (s : R)
    (hx : ∀ j, P.dx (v j)=if j=Axis.X then 1 else 0)
    (hr : ∀ j, P.dy (v j)=if j=Axis.y then 1 else 0)
    (ht : ∀ j, D (v j)=if j=Axis.t then 1 else 0) (reg : Regular v s)
    (k : Fin 16) (hc : stepChecks k.val=true) :
    Exact P (D (model.value (reducedForm k.val) v/s) - model.value (reducedForm (k.val+1)) v/s) :=
  ⟨_,_,step_explicit P D v s hx hr ht reg k hc⟩

end P10_A264947.Type31.Hermite
