import P10_A264947.Type22HermiteAssembly
import P10_A264947.Type22ParameterPoles
import P10_A264947.Type22Angular
import P10_A264947.Type22LargeRadii

/-! The regularity hypotheses of the archived differential operator on
every actual sheet of the base integration torus. -/
namespace P10_A264947.Type22.Hermite
open Grid Type22Chart RowSpectrum TorusComponents
open scoped Type211.Hermite

private def digits : Expr → List ℤ
  | .const c => [c]
  | .add (.const c) (.mul (.var .t) tail) => c :: digits tail
  | .add p (.mul (.var .y) (.const 0)) => digits p
  | _ => []

private def fromDigits : List ℤ → Expr
  | [] => .const 0
  | c::cs => .add (.const c) (.mul (.var .t) (fromDigits cs))

private theorem digits_eval (v : Axis → ℂ) (cs : List ℤ) :
    (fromDigits cs).eval v = Type22Poles.horner cs (v .t) := by
  induction cs with
  | nil => simp [fromDigits,Expr.eval,Type22Poles.horner]
  | cons c cs ih => simpa only [fromDigits,Expr.eval,Type22Poles.horner,ih]

private def safeExpr (e : Expr) := Type22Poles.safeBoth (digits e) &&
  (e-fromDigits (digits e)).tidy.normZero

/-- Both the raw fractions and the common denominators used to clear them
in the certificate avoid the two parameter disks. -/
private theorem regular_scalars :
    safeExpr binit.den=true ∧ (∀ i : Fin 7, safeExpr (reducedForm i.val).den=true) ∧
    (∀ i : Fin 6, safeExpr (reductionPrimitive i.val).den=true) ∧ safeExpr terminalDen=true ∧
    ∀ i : Fin 6, safeExpr (relDen (7+i.val))=true := by native_decide

private theorem safe_specialize (v : Axis → ℂ) (ht : v .t≠0)
    (gap : ‖v .t‖ ≤ 1/1000 ∨ 1000 ≤ ‖v .t‖) (e : Expr) (h : safeExpr e=true) :
    e.eval v ≠ 0 := by
  obtain ⟨hb,he⟩ := Bool.and_eq_true_iff.mp h
  have eq := Expr.normZero_sound _ he v
  simp only [Expr.eval_tidy,eval_sub,sub_eq_zero,digits_eval] at eq
  rw [eq]
  exact Type22Poles.nonzero _ _ ht gap hb

/-- Actual regularity for normalized colors on any torus in the coefficient-gap
region with distinct colors and simple spectrum. -/
theorem physical_regular_of_gap (w : Fin 4 → ℂ) (he4 : e4 w=1) (hdisc : RegularSpectrum.disc (e2 w) (e3 w)≠0)
    (hvd : Type4Chart.colorVand w≠0) (hgap : PairGap (e2 w) (e3 w)) {u v : ℂ} (hne : u≠v)
    (hu : u^4=e2 w*u^2+2*e3 w*u+3) (hv : v^4=e2 w*v^2+2*e3 w*v+3) :
    let q := u+v
    let p := u*v
    ChartRegular (coords (Xc (e1 w) q) (Yc q p) (Tc p)) (4*(Type4Chart.colorVand w/p^3)) := by
  let q := u+v
  let p := u*v
  let V := coords (Xc (e1 w) q) (Yc q p) (Tc p)
  let h := Type4Chart.colorVand w/p^3
  obtain ⟨hq,hp,hy,h4,hc,hf,hb,ht,h1,h9⟩ := gap_pair_regular hgap hdisc hne hu hv
  have hG : hermiteDenominator (Yc q p) (Tc p) ≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hy h4) hc) hf) hb) ht) h1) h9) (by norm_num)
  have hs : h^2 = Type22Chart.delta (V .X) (V .y) (V .t) := signed_delta w u v hne hu hv he4 hq
  have hz : h≠0 := div_ne_zero hvd (pow_ne_zero _ hp)
  have fn : e3 w≠0 := by
    intro hzero
    unfold PairGap at hgap
    rw [hzero,norm_zero] at hgap
    linarith [norm_nonneg (e2 w)]
  have gap : ‖V .t‖ ≤ 1/1000 ∨ 1000 ≤ ‖V .t‖ := mellin_parameter_gap _ _ p hp
    (product_resolvent fn hne hu hv).2.2 hgap
  have ok := safe_specialize V ht gap
  have data := chart_values V
  change ChartRegular V (4*h)
  refine {
    root := ?_
    root_ne := mul_ne_zero (by norm_num) hz
    yne := hy
    G := ?_
    wz := by change (2:ℂ)≠0; norm_num
    wt := by change (4:ℂ)≠0; norm_num
    initial_den := ok _ regular_scalars.1
    fden := fun k => ok _ (regular_scalars.2.1 k)
    bden := fun k => ok _ (regular_scalars.2.2.1 k)
    leading := ?_
    amplitude := ?_
    terminal := ok _ regular_scalars.2.2.2.1
    relation := fun k => ok _ (regular_scalars.2.2.2.2 k) }
  · rw [data.1,← hs]; ring
  · rw [data.2.2.2]; exact mul_ne_zero (by norm_num) hG
  · rw [Type22.leading]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)) (pow_ne_zero _ ht)
  · rw [data.2.2.1]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h4)) hf

/-- In particular, every actual pair above the fixed base radii meets all
regularity conditions of the checked operator. -/
theorem physical_regular (θ : Phase) {u v : ℂ} (hne : u≠v)
    (hu : u^4=e2 (torusWeights baseRadii θ)*u^2+2*e3 (torusWeights baseRadii θ)*u+3)
    (hv : v^4=e2 (torusWeights baseRadii θ)*v^2+2*e3 (torusWeights baseRadii θ)*v+3) :
    let w := torusWeights baseRadii θ
    let q := u+v
    let p := u*v
    ChartRegular (coords (Xc (e1 w) q) (Yc q p) (Tc p)) (4*(Type4Chart.colorVand w/p^3)) := by
  have he4 : e4 (torusWeights baseRadii θ)=1 := by
    simpa only [e4,Fin.prod_univ_four] using prod_torusWeights baseRadii baseRadii_prod θ
  exact physical_regular_of_gap _ he4 (base_regular θ) (base_vand_ne θ) (base_pairGap θ) hne hu hv

end P10_A264947.Type22.Hermite
