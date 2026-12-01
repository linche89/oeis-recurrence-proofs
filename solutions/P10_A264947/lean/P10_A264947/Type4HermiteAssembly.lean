import P10_A264947.Type4HermiteInitial
import P10_A264947.Type4HermiteDerivative
import P10_A264947.Type4HermiteTerminal
import P10_A264947.Type4EulerBasis

/-! The archived fourth-power amplitude, its six Hermite derivatives and its
terminal primitives give the compressed type-4 operator on a regular chart. -/
namespace P10_A264947.Type4.Hermite
open Grid Mellin EulerAction Finset

variable {F : Type*} [Field F]

/-- Finite list of poles required by the archived representatives. -/
structure ChartRegular (v : Axis → F) : Prop where
  amplitude : amplitudeDenominator (v .y) (v .t) ≠ 0
  poles : poleProduct.eval v ≠ 0
  initial : initialPrimitive.den.eval v ≠ 0
  reducedDen : ∀ k : Fin 7, (reduced k.val).den.eval v ≠ 0
  primitiveDen : ∀ k : Fin 6, (primitive k.val).den.eval v ≠ 0
  terminal : finalDen.eval v ≠ 0

/-- Original amplitude on the elliptic chart. -/
def chartAmplitude (v : Axis → F) (s : F) : F :=
  (v .X+2-v .y-2*v .t)^4/(amplitudeDenominator (v .y) (v .t))^3/s

private def XFree (f : Form) := (∀ i, (f.coeffs i).bound .X = 0) ∧ f.den.bound .X = 0

private theorem inner_bound (cs : List String) :
    ((cs.foldr (fun c acc => Expr.add (.const c.toInt!) (.mul (.var .t) acc))
      (.const 0)).bound .X) = 0 := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simpa [Expr.bound] using ih

private theorem outer_bound (rows : List String) :
    ((rows.foldr (fun c acc => Expr.add
      ((c.splitOn ",").foldr (fun p sum => Expr.add (.const p.toInt!) (.mul (.var .t) sum)) (.const 0))
      (.mul (.var .y) acc)) (.const 0)).bound .X) = 0 := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => simp [Expr.bound, inner_bound, ih]

private theorem initial_free : XFree initialPrimitive :=
  ⟨fun _ => outer_bound _, outer_bound _⟩

private theorem reduced_free (k : ℕ) : XFree (reduced k) :=
  ⟨fun _ => outer_bound _, outer_bound _⟩

private theorem primitive_free (k : ℕ) : XFree (primitive k) :=
  ⟨fun _ => outer_bound _, outer_bound _⟩

variable [CharZero F]

theorem common_ne (v : Axis → F) (ht : v .t ≠ 0) (a : Fin 2) :
    (commonScale a).eval v ≠ 0 := by
  by_cases h : a=0 <;> simp [commonScale, h, ht, eval_expr_nat v 1, eval_expr_nat v 2]

omit [CharZero F] in
private theorem fraction_den (v : Axis → F) (h : ChartRegular v) (f : Form) (hf : f.den.eval v ≠ 0) :
    f.fraction.den.eval v ≠ 0 := mul_ne_zero hf (pow_ne_zero _ h.poles)

private theorem cov_den (v : Axis → F) (ht : v .t ≠ 0) (h : ChartRegular v) (a : Fin 2)
    (f : Form) (hf : f.den.eval v ≠ 0) : (covariant a f).den.eval v ≠ 0 :=
  mul_ne_zero (mul_ne_zero (common_ne v ht a) (pow_ne_zero _ hf)) (pow_ne_zero _ h.poles)

variable [Algebra ℚ F]

private theorem differentiate_form (v : Axis → F) (ht : v .t ≠ 0) (h : ChartRegular v)
    (Dx Du : Derivation ℚ F F) (a : Fin 2) (hx : ∀ j, Dx (v j) = if j = Axis.X then 1 else 0)
    (hu : ∀ j, Du (v j) = if j = direction a then 1 else 0)
    (s : F) (hs : s^2=delta.eval v) (hne : s ≠ 0) (f : Form) (hf : f.den.eval v ≠ 0)
    (hfree : XFree f) :
    Du (f.fraction.value v/s) = (covariant a f).value v/s + Dx (exactPrimitive a f v s) := by
  have hrow (i : Fin 3) : (connection a i).denominator.eval v ≠ 0 := by
    intro hz
    have he := connection_scale v a i
    rw [hz, mul_zero] at he
    exact mul_ne_zero (common_ne v ht a) h.poles he.symm
  exact covariant_derivative a f v Dx Du hx hu s hs hne hrow hf h.poles (common_ne v ht a)
    (fun i => x_constant v Dx hx _ (hfree.1 i)) (x_constant v Dx hx _ hfree.2)
    (x_constant v Dx hx _ (by rfl))

private theorem leading_check :
    ((deltaCoeff 4).add (.mul (.const 27) (.pow (.var .t) 2))).tidy.normZero = true := by
  native_decide

omit [Algebra ℚ F] in
theorem leading_coeff_ne (v : Axis → F) (ht : v .t ≠ 0) : chartCoeff v 4 ≠ 0 := by
  have he := Expr.normZero_sound _ leading_check v
  rw [Expr.eval_tidy] at he
  have he : chartCoeff v 4 + (27 : F)*(v .t)^2 = 0 := by simpa [chartCoeff, Expr.eval] using he
  intro hz
  rw [hz, zero_add] at he
  exact mul_ne_zero (by norm_num : (27 : F) ≠ 0) (pow_ne_zero _ ht) he

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra K F] [IsScalarTower ℚ K F]

def initialX (v : Axis → F) (s : F) : F :=
  xPrimitive (v .X) (2-v .y-2*v .t) (chartCoeff v)*s/(amplitudeDenominator (v .y) (v .t))^3 -
    exactPrimitive 0 initialPrimitive v s

def initialY (v : Axis → F) (s : F) : F := initialPrimitive.fraction.value v/s

/-- The first archived y-primitive accounts for the exact difference between
the original amplitude and its first reduced representative. -/
theorem initial_explicit (P : ClosedPeriod K F) (v : Axis → F) (h : ChartRegular v)
    (hx : ∀ i, P.dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, P.dy (v i) = if i = Axis.y then 1 else 0)
    (s : F) (hs : s^2=delta.eval v) (hs0 : s ≠ 0) (ht : v .t ≠ 0) :
    chartAmplitude v s - (reduced 0).fraction.value v/s =
      P.dx (initialX v s) + P.dy (initialY v s) := by
  let H := amplitudeDenominator (v .y) (v .t)
  let c := 2-v .y-2*v .t
  let B := xPrimitive (v .X) c (chartCoeff v)*s
  have hd := leading_coeff_ne v ht
  have hraw : raw.den.eval v ≠ 0 := by
    rw [raw_den_eval]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd)) (pow_ne_zero 3 h.amplitude)
  have hrel : raw.value v = (reduced 0).fraction.value v + (covariant 0 initialPrimitive).value v :=
    reduction_identity v 0 hraw (fraction_den v h _ (h.reducedDen 0)) (cov_den v ht h _ _ h.initial)
  have dy := differentiate_form v ht h (P.dx.restrictScalars ℚ) (P.dy.restrictScalars ℚ) 0 hx
    (by simpa [direction] using hy) s hs hs0 initialPrimitive h.initial initial_free
  change P.dy (initialPrimitive.fraction.value v/s) = _ + P.dx _ at dy
  have num (n : ℕ) [n.AtLeastTwo] : P.dx (ofNat(n) : F) = 0 := by
    simpa only [Nat.cast_ofNat] using P.dx.map_natCast (ofNat(n) : ℕ)
  have dp : P.dx H = 0 := by simp [H, amplitudeDenominator, Derivation.leibniz, hx, num]
  have dB : P.dx (B/H^3) = P.dx B/H^3 := by
    rw [Derivation.leibniz_div]
    simp [Derivation.leibniz_pow, dp, smul_eq_mul]
    field_simp [show H ≠ 0 from h.amplitude]
  have amp : (v .X+c)^4/s = reducedAmplitude (v .X) c (chartCoeff v)/s + P.dx B :=
    amplitude_exact v (P.dx.restrictScalars ℚ) hx s hs hs0 ht
  have orig : chartAmplitude v s = raw.value v/s + P.dx (B/H^3) := by
    rw [dB, raw_value v hd h.amplitude]
    change (v .X+2-v .y-2*v .t)^4/H^3/s = _ / H^3/s + _
    rw [show v .X+2-v .y-2*v .t=v .X+c by dsimp only [c]; ring]
    calc
      _ = ((v .X+c)^4/s)/H^3 := by ring
      _ = _ := by rw [amp, add_div]; ring
  change _ = P.dx (B/H^3-exactPrimitive 0 initialPrimitive v s) +
    P.dy (initialPrimitive.fraction.value v/s)
  rw [map_sub, orig, dy, hrel, add_div]
  ring

theorem initial_exact (P : ClosedPeriod K F) (v : Axis → F) (h : ChartRegular v)
    (hx : ∀ i, P.dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, P.dy (v i) = if i = Axis.y then 1 else 0)
    (s : F) (hs : s^2=delta.eval v) (hs0 : s ≠ 0) (ht : v .t ≠ 0) :
    Exact P (chartAmplitude v s - (reduced 0).fraction.value v/s) :=
  ⟨initialX v s, initialY v s, initial_explicit P v h hx hy s hs hs0 ht⟩

def stepX (v : Axis → F) (s : F) (k : Fin 6) : F :=
  exactPrimitive 1 (reduced k.val) v s - exactPrimitive 0 (primitive k.val) v s

def stepY (v : Axis → F) (s : F) (k : Fin 6) : F := (primitive k.val).fraction.value v/s

/-- Every one of the six archived derivatives differs from the next
representative by the displayed pair of transverse primitives. -/
theorem step_explicit (P : ClosedPeriod K F) (D : Derivation K F F)
    (v : Axis → F) (h : ChartRegular v)
    (hx : ∀ i, P.dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, P.dy (v i) = if i = Axis.y then 1 else 0)
    (hD : ∀ i, D (v i) = if i = Axis.t then 1 else 0)
    (s : F) (hs : s^2=delta.eval v) (hs0 : s ≠ 0) (ht : v .t ≠ 0) (k : Fin 6) :
    D ((reduced k.val).fraction.value v/s) - (reduced (k.val+1)).fraction.value v/s =
      P.dx (stepX v s k) + P.dy (stepY v s k) := by
  let k' : Fin 7 := ⟨k.val+1, by omega⟩
  have hd := h.reducedDen k.castSucc
  have hb := h.primitiveDen k
  have hr := reduction_identity v k'
  simp only [relation, k', Nat.add_one_ne_zero, if_false, Nat.add_one_sub_one] at hr
  specialize hr (cov_den v ht h _ _ hd) (fraction_den v h _ (h.reducedDen k')) (cov_den v ht h _ _ hb)
  have dt := differentiate_form v ht h (P.dx.restrictScalars ℚ) (D.restrictScalars ℚ) 1 hx
    (by simpa [direction] using hD) s hs hs0 (reduced k.val) hd (reduced_free _)
  have dy := differentiate_form v ht h (P.dx.restrictScalars ℚ) (P.dy.restrictScalars ℚ) 0 hx
    (by simpa [direction] using hy) s hs hs0 (primitive k.val) hb (primitive_free _)
  change D _ = _ + P.dx _ at dt
  change P.dy _ = _ + P.dx _ at dy
  change _ = P.dx (exactPrimitive 1 (reduced k.val) v s - exactPrimitive 0 (primitive k.val) v s) +
    P.dy ((primitive k.val).fraction.value v/s)
  rw [map_sub, dt, dy, hr, add_div]
  ring

theorem step_exact (P : ClosedPeriod K F) (D : Derivation K F F)
    (v : Axis → F) (h : ChartRegular v)
    (hx : ∀ i, P.dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, P.dy (v i) = if i = Axis.y then 1 else 0)
    (hD : ∀ i, D (v i) = if i = Axis.t then 1 else 0)
    (s : F) (hs : s^2=delta.eval v) (hs0 : s ≠ 0) (ht : v .t ≠ 0) (k : Fin 6) :
    Exact P (D ((reduced k.val).fraction.value v/s) - (reduced (k.val+1)).fraction.value v/s) :=
  ⟨stepX v s k, stepY v s k, step_explicit P D v h hx hy hD s hs hs0 ht k⟩

variable [CharZero K]

/-- The ordinary order-six operator annihilates the original chart amplitude
modulo the two transverse derivations. -/
theorem ordinary_exact (P : ClosedPeriod K F) (D : Derivation K F F)
    (v : Axis → F) (h : ChartRegular v)
    (hx : ∀ i, P.dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, P.dy (v i) = if i = Axis.y then 1 else 0)
    (hD : ∀ i, D (v i) = if i = Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cy : Function.Commute D P.dy)
    (s : F) (hs : s^2 = delta.eval v) (hs0 : s ≠ 0) (ht : v .t ≠ 0) :
    Exact P (∑ k : Fin 7, (operatorRow k).eval v * D^[k.val] (chartAmplitude v s)) := by
  let coeff (k : ℕ) := (operatorRow (Fin.ofNat 7 k)).eval v
  have hcoeff (k : Fin 7) : coeff k.val = (operatorRow k).eval v := by
    have hk : Fin.ofNat 7 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simp only [coeff, hk]
  have tend := terminal_exact P v hx hy s hs hs0 h.terminal h.poles h.reducedDen
  have he := hermite_operator_exact P D cx cy (chartAmplitude v s)
    (fun k => (reduced k).fraction.value v/s) coeff 6 (initial_exact P v h hx hy s hs hs0 ht)
    (fun k hk => step_exact P D v h hx hy hD s hs hs0 ht ⟨k,hk⟩)
    (fun k _ => operatorRow_constant v (P.dx.restrictScalars ℚ) .X (Or.inl rfl) hx (Fin.ofNat 7 k))
    (fun k _ => operatorRow_constant v (P.dy.restrictScalars ℚ) .y (Or.inr rfl) hy (Fin.ofNat 7 k))
  have term : Exact P (∑ k ∈ range (6+1), coeff k * ((reduced k).fraction.value v/s)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [hcoeff] using tend
  specialize he term
  rw [← Fin.sum_univ_eq_sum_range] at he
  simpa only [hcoeff] using he

/-- The actual compressed operator applied to the chart amplitude is a sum of
an X-derivative and a y-derivative. This algebraic identity is independent
of the integration functional of the closed period. -/
theorem chart_type4_exact (check : Checks.ore4_check = true)
    (P : ClosedPeriod K F) (D : Derivation K F F) (v : Axis → F) (h : ChartRegular v)
    (hx : ∀ i, P.dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, P.dy (v i) = if i = Axis.y then 1 else 0)
    (hD : ∀ i, D (v i) = if i = Axis.t then 1 else 0)
    (cx : Function.Commute D P.dx) (cy : Function.Commute D P.dy)
    (hθ : ∀ f, P.theta f = (P.t : F)*D f) (ht : v .t = (P.t : F))
    (s : F) (hs : s^2 = delta.eval v) (hs0 : s ≠ 0)
    (unitS : IsUnit (val (P.t : F) denominator)) : type4_exact P (chartAmplitude v s) := by
  have comm (d : Derivation K F F) (dc : d (P.t : F)=0) (cd : Function.Commute D d) :
      Function.Commute P.theta d := by
    intro f
    simp only [hθ, Derivation.leibniz, smul_eq_mul, dc, mul_zero, add_zero, cd f]
  apply base_exact_implies_compressed check P _ (comm _ P.dx_t cx) (comm _ P.dy_t cy) unitS
  apply baseTheta_exact_of_ordinary P D hθ v ht
  exact ordinary_exact P D v h hx hy hD cx cy s hs hs0 (ht ▸ P.t.ne_zero)

/-- Field-level identity for the finite list of differentiated chart functions.
Its conclusion provides the two primitives for the compressed operator without
requiring an integration functional on the whole field. -/
theorem chart_divergence (check : Checks.ore4_check = true)
    (Dx Dy D : Derivation K F F) (v : Axis → F) (h : ChartRegular v)
    (hx : ∀ i, Dx (v i) = if i = Axis.X then 1 else 0)
    (hy : ∀ i, Dy (v i) = if i = Axis.y then 1 else 0)
    (hD : ∀ i, D (v i) = if i = Axis.t then 1 else 0)
    (cx : Function.Commute D Dx) (cy : Function.Commute D Dy)
    (t : Fˣ) (ht : v .t = (t : F)) (s : F) (hs : s^2 = delta.eval v) (hs0 : s ≠ 0)
    (unitS : IsUnit (val (t : F) denominator)) :
    ∃ bx by_ : F, (∑ j : Fin 6, ∑ k : Fin type4Q.length,
      (((type4Q.getD k []).getD (5-j.val) 0 : ℤ) : F) *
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
  exact chart_type4_exact check P D v h hx hy hD cx cy (fun _ => rfl) ht s hs hs0 unitS

end P10_A264947.Type4.Hermite
