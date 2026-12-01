import P10_A264947.QuadraticChartPairData
import P10_A264947.QuadraticChartPeriod
import P10_A264947.OrdinaryRestriction

namespace P10_A264947.QuadraticChart
open Type4.RationalChart Type211 Finset MeasureTheory
noncomputable section
variable {r : Fin 4 → ℂ} {δ : F} {forms : Fin 3 → PairForm r}

theorem PairChart.value_coord (C : PairChart r δ forms) (p : PairPoint) (hp : OnPair r p) (j : Fin 3) :
    C.value (C.domain.coord j) p = C.point p j :=
  C.domain.eval_coord ⟨p,hp⟩ j

/-- The t row is logarithmic; the other two rows are ordinary partials. -/
theorem PairChart.value_log_partial (C : PairChart r δ forms) (nz : δ≠0) (f : C.domain.algebra)
    (p : PairPoint) (hp : OnPair r p) (j : Fin 3) :
    C.value (C.domain.logDerivs nz j f) p =
      (if j=2 then C.point p 2 else 1)*C.value (C.domain.partial nz j f) p := by
  fin_cases j
  · change C.value (C.domain.partial nz 0 f) p = 1 * C.value (C.domain.partial nz 0 f) p
    rw [one_mul]
  · change C.value (C.domain.partial nz 1 f) p = 1 * C.value (C.domain.partial nz 1 f) p
    rw [one_mul]
  · change C.value (C.domain.coord 2 * C.domain.partial nz 2 f) p =
      C.point p 2 * C.value (C.domain.partial nz 2 f) p
    simp only [C.value_at p hp,map_mul,C.domain.eval_coord]
    rfl

theorem PairChart.value_ordinary_t (C : PairChart r δ forms) (nz : δ≠0) (f : C.domain.algebra)
    (p : PairPoint) (hp : OnPair r p) (ht : C.point p 2≠0) :
    C.value (C.domain.partial nz 2 f) p = C.value (C.domain.logDerivs nz 2 f) p / C.point p 2 := by
  rw [C.value_log_partial nz f p hp 2,if_pos rfl]
  field_simp

theorem PairChart.log_gradient (C : PairChart r δ forms) (nz : δ≠0) (f : C.domain.algebra) :
    PairGradient r (C.value f) (fun k p => ∑ j,C.value (C.domain.logDerivs nz j f) p *
      formMatrix forms p j k) := by
  intro k θ x u v
  dsimp only
  intro hp hu hv
  let p : PairPoint := (angleShift k x+θ,u x,v x)
  have hpair : OnPair r p := hp
  apply (C.ordinary_gradient nz f k θ x u v hp hu hv).congr_deriv
  change (∑ j,C.value (C.domain.partial nz j f) p*pairSpeeds forms C.point p k j) =
    ∑ j,C.value (C.domain.logDerivs nz j f) p*formMatrix forms p j k
  apply sum_congr rfl
  intro j _
  rw [C.value_log_partial nz f p hpair j]
  fin_cases j <;> simp [pairSpeeds] <;> ring

def PairChart.pairEvaluation (C : PairChart r δ forms) (nz : δ≠0) :
    PairEvaluation forms (C.domain.logDerivs nz) where
  val := C.value
  atPair p hp := ⟨C.domain.evaluation ⟨p,hp⟩,fun f => C.value_at p hp f⟩
  regular := C.value_regular
  gradient := C.log_gradient nz

/-- This period integrates the sheet pullback over the original ordered
root-pair torus. Its third derivation is t times the ordinary t-derivative. -/
def PairChart.period (C : PairChart r δ forms) (reg : TorusComponents.IsRegular r)
    (nz : δ≠0) (nt : ∀ p, OnPair r p → C.point p 2≠0) : Mellin.ClosedPeriod ℂ C.domain.algebra :=
  let nt' := fun p : {p // OnPair r p} => nt p.val p.property
  let eq := C.domain.logDerivs_t nz nt'
  pairClosedPeriod reg forms (C.domain.logDerivs nz) (C.pairEvaluation nz)
    (C.domain.parameterUnit nt') eq.1 eq.2.1 eq.2.2

theorem PairChart.integral_eq (C : PairChart r δ forms) (reg : TorusComponents.IsRegular r)
    (nz : δ≠0) (nt : ∀ p, OnPair r p → C.point p 2≠0) (f : C.domain.algebra) :
    (C.period reg nz nt).integrate f =
      ∫ θ, pairTrace r (fun p => C.value f p*(formMatrix forms p).det) θ ∂torusMeasure := rfl

theorem PairChart.period_theta (C : PairChart r δ forms) (reg : TorusComponents.IsRegular r)
    (nz : δ≠0) (nt : ∀ p, OnPair r p → C.point p 2≠0) (f : C.domain.algebra) :
    (C.period reg nz nt).theta f = C.domain.coord 2 * C.domain.partial nz 2 f := rfl

theorem PairChart.value_mul (C : PairChart r δ forms) (f g : C.domain.algebra)
    (p : PairPoint) (hp : OnPair r p) : C.value (f*g) p=C.value f p*C.value g p := by
  simp only [C.value_at p hp,map_mul]

theorem PairChart.value_parameter_zpow (C : PairChart r δ forms) (reg : TorusComponents.IsRegular r)
    (nz : δ≠0) (nt : ∀ p, OnPair r p → C.point p 2≠0) (n : ℤ) (p : PairPoint) (hp : OnPair r p) :
    C.value ((((C.period reg nz nt).t^n : C.domain.algebraˣ) : C.domain.algebra)) p=(C.point p 2)^n := by
  let ψ := C.domain.evaluation ⟨p,hp⟩
  let t := (C.period reg nz nt).t
  have hu : ψ (((t^n:C.domain.algebraˣ):C.domain.algebra)) = ψ (t:C.domain.algebra)^n := by
    change ((Units.map ψ.toMonoidHom (t^n) : ℂˣ):ℂ) = _
    rw [map_zpow,Units.val_zpow_eq_zpow_val]
    rfl
  rw [C.value_at p hp]
  change ψ (((t^n:C.domain.algebraˣ):C.domain.algebra)) = _
  rw [hu]
  exact congrArg (fun v : ℂ => v^n) (C.value_coord p hp 2)

theorem PairChart.moment_eq (C : PairChart r δ forms) (reg : TorusComponents.IsRegular r)
    (nz : δ≠0) (nt : ∀ p, OnPair r p → C.point p 2≠0) (n : ℤ) (f : C.domain.algebra) :
    Mellin.moment (C.period reg nz nt) n f =
      ∫ θ, pairTrace r (fun p => C.point p 2^(-n)*C.value f p*(formMatrix forms p).det) θ ∂torusMeasure := by
  unfold Mellin.moment
  rw [C.integral_eq]
  apply integral_congr_ae
  filter_upwards with θ
  apply pairTrace_congr reg
  intro u v hp
  rw [C.value_mul _ _ _ hp,C.value_parameter_zpow reg nz nt (-n) _ hp]

theorem PairChart.period_dt (C : PairChart r δ forms) (reg : TorusComponents.IsRegular r)
    (nz : δ≠0) (nt : ∀ p, OnPair r p → C.point p 2≠0) (f : C.domain.algebra) :
    Mellin.dt (C.period reg nz nt) f = C.domain.partial nz 2 f := by
  rw [Mellin.dt,C.period_theta]
  change (((C.period reg nz nt).t⁻¹ : C.domain.algebraˣ):C.domain.algebra) *
    (((C.period reg nz nt).t:C.domain.algebra)*C.domain.partial nz 2 f) = _
  rw [←mul_assoc,Units.inv_mul,one_mul]

variable [Fact (∀ z : F, z^2≠δ+0*z)]

theorem field_dt (nz : δ≠0) (f : Cover δ) :
    Mellin.dt (fieldPeriod nz) f = liftDeriv δ nz (parameterDeriv 2) f := by
  have ht : (fieldPeriod nz).theta f =
      ((fieldPeriod nz).t : Cover δ)*liftDeriv δ nz (parameterDeriv 2) f := rfl
  rw [Mellin.dt,ht,←mul_assoc,Units.inv_mul,one_mul]

/-- Regular primitives of the ambient field certificate are also primitives
for the actual contour period. -/
theorem PairChart.exact_restrict (C : PairChart r δ forms) (reg : TorusComponents.IsRegular r)
    (nz : δ≠0) (nt : ∀ p, OnPair r p → C.point p 2≠0) (op : List (List ℤ)) (f : C.domain.algebra)
    (h : Type4.Hermite.ExactIn C.domain.algebra (fieldPeriod nz) (EulerAction.action (fieldPeriod nz) op f.val)) :
    EulerAction.Exact (C.period reg nz nt) (EulerAction.action (C.period reg nz nt) op f) :=
  EulerAction.exact_restrict C.domain.algebra (fieldPeriod nz) (C.period reg nz nt)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) op f h

/-- The ordinary t-differential equation descends with its original finite
coefficient list, without conversion to Euler derivatives. -/
theorem PairChart.ordinary_restrict (C : PairChart r δ forms) (reg : TorusComponents.IsRegular r)
    (nz : δ≠0) (nt : ∀ p, OnPair r p → C.point p 2≠0)
    {n : ℕ} (coeff : Fin n → C.domain.algebra) (f : C.domain.algebra)
    (h : Type4.Hermite.ExactIn C.domain.algebra (fieldPeriod nz)
      (∑ i : Fin n,(coeff i).val*(Mellin.dt (fieldPeriod nz))^[i.val] f.val)) :
    EulerAction.Exact (C.period reg nz nt)
      (∑ i : Fin n,coeff i*(Mellin.dt (C.period reg nz nt))^[i.val] f) := by
  apply EulerAction.ordinary_exact_restrict C.domain.algebra (fieldPeriod nz) (C.period reg nz nt)
    (fun _ => rfl) (fun _ => rfl) (Mellin.dt (fieldPeriod nz)) (Mellin.dt (C.period reg nz nt)) _ coeff f h
  intro a
  rw [C.period_dt,field_dt]
  rfl

end
end P10_A264947.QuadraticChart
