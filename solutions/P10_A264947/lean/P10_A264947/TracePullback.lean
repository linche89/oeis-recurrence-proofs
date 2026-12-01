import P10_A264947.Type4Angular
import P10_A264947.TorusPullback

/-! Stokes after pulling a chart on the quartic cover back to three angular
coordinates. The coefficient of a primitive can permute with the sheets.
Only its finite trace is integrated, so no global root numbering is needed. -/
namespace P10_A264947.TracePullback

open RegularSpectrum RowSpectrum MeasureTheory Finset TorusCalculus
open scoped Topology

abbrev Point := Phase × ℂ
abbrev Value := Point → ℂ
abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℂ

def OnRoot (r : Fin 4 → ℂ) (p : Point) : Prop :=
  p.2^4 = (torusCoefficients r p.1).1 * p.2^2 + 2*(torusCoefficients r p.1).2*p.2 + 3

def RegularAtRoots (r : Fin 4 → ℂ) (f : Value) : Prop :=
  ∀ p, OnRoot r p → ContinuousAt f p

def HasSheetGradient (r : Fin 4 → ℂ) (f : Value) (g : Fin 3 → Value) : Prop :=
  ∀ i θ x (z : ℝ → ℂ),
    let η := fun s => angleShift i s + θ
    let w := torusWeights r (η x)
    OnRoot r (η x,z x) → HasDerivAt z (Type4.rootSpeed w (z x) i) x →
      HasDerivAt (fun s => f (η s,z s)) (g i (η x,z x)) x

/-- Rows of J are the pullbacks of the chart one-forms. H gives their
angular partial derivatives, including the derivative of the spectral root. -/
structure Chart (r : Fin 4 → ℂ) where
  J : Point → Matrix3
  H : Fin 3 → Fin 3 → Fin 3 → Value
  continuous_J : ∀ a i, RegularAtRoots r (fun p => J p a i)
  continuous_H : ∀ a i k, RegularAtRoots r (H a i k)
  partial_J : ∀ a i, HasSheetGradient r (fun p => J p a i) (H a i)
  symmetric : ∀ a i k p, OnRoot r p → H a i k p = H a k i p

noncomputable def trace (r : Fin 4 → ℂ) (f : Value) (θ : Phase) : ℂ :=
  rootTrace (torusCoefficients r θ) fun u => f (θ,u)

private theorem trace_congr {r} (reg : TorusComponents.IsRegular r) {θ} {f g : Value}
    (h : ∀ u, OnRoot r (θ,u) → f (θ,u)=g (θ,u)) : trace r f θ = trace r g θ := by
  obtain ⟨l,hi,hr⟩ := exists_simple_roots _ _ (reg θ)
  unfold trace
  rw [rootTrace_eq _ l hi hr,rootTrace_eq _ l hi hr]
  exact sum_congr rfl fun i _ => h _ (hr i)

private theorem trace_continuous {r} (reg : TorusComponents.IsRegular r) (f : Value)
    (hc : RegularAtRoots r f) : Continuous (trace r f) :=
  continuous_iff_continuousAt.mpr fun θ => continuousAt_rootTrace _ _
    (continuous_torusCoefficients r).continuousAt (reg θ) f (fun u h => hc _ h)

private def cyclicL : Fin 3 → Fin 3 := ![1,2,0]
private def cyclicR : Fin 3 → Fin 3 := ![2,0,1]

private def minor (J : Matrix3) (b c i j : Fin 3) : ℂ :=
  J b i * J c j - J b j * J c i

private def minorD {r} (C : Chart r) (b c k i j : Fin 3) (p : Point) : ℂ :=
  (C.H b i k p * C.J p c j + C.J p b i * C.H c j k p) -
    (C.H b j k p * C.J p c i + C.J p b j * C.H c i k p)

private theorem minor_closed {r} (C : Chart r) (b c : Fin 3) (p : Point) (hp : OnRoot r p) :
    ∑ k, minorD C b c k (cyclicL k) (cyclicR k) p = 0 := by
  simp only [Fin.sum_univ_three,minorD]
  dsimp [cyclicL,cyclicR]
  rw [C.symmetric b 1 0 p hp,C.symmetric b 2 0 p hp,C.symmetric b 2 1 p hp,
    C.symmetric c 1 0 p hp,C.symmetric c 2 0 p hp,C.symmetric c 2 1 p hp]
  ring

private theorem cofactor_contraction (J : Matrix3) (a : Fin 3) (v : Fin 3 → ℂ) :
    (∑ k, (∑ j, v j * J j k) * minor J (cyclicL a) (cyclicR a) (cyclicL k) (cyclicR k)) =
        v a * J.det := by
  fin_cases a <;> simp [Fin.sum_univ_three,minor,cyclicL,cyclicR,Matrix.det_fin_three] <;> ring

/-- A chart-coordinate derivative times the logarithmic volume is the angular
divergence of three cofactor-weighted primitives on the quartic cover. -/
theorem stokes {r} (reg : TorusComponents.IsRegular r) (C : Chart r)
    (f : Value) (v : Fin 3 → Value)
    (hf : RegularAtRoots r f) (hv : ∀ j, RegularAtRoots r (v j))
    (hd : HasSheetGradient r f (fun k p => ∑ j, v j p * C.J p j k)) (a : Fin 3) :
    (∫ θ, trace r (fun p => v a p * (C.J p).det) θ ∂torusMeasure) = 0 := by
  let b := cyclicL a
  let c := cyclicR a
  let B (k : Fin 3) (p : Point) := f p * minor (C.J p) b c (cyclicL k) (cyclicR k)
  let V (k : Fin 3) (p : Point) :=
    (∑ j, v j p * C.J p j k) * minor (C.J p) b c (cyclicL k) (cyclicR k) +
      f p * minorD C b c k (cyclicL k) (cyclicR k) p
  have hc (k θ u) (hu : OnRoot r (θ,u)) : ContinuousAt (V k) (θ,u) := by
    dsimp only [V,minor,minorD,Fin.sum_univ_three]
    repeat' first | exact hf _ hu | exact hv _ _ hu | exact C.continuous_J _ _ _ hu |
      exact C.continuous_H _ _ _ _ hu | apply ContinuousAt.add | apply ContinuousAt.sub |
      apply ContinuousAt.mul
    exact continuousAt_const
  have hzero := integral_traced_divergence r reg B V hc (by
    intro k θ x z
    dsimp only
    intro hroot hz
    have partialJ (j i : Fin 3) := C.partial_J j i k θ x z hroot hz
    exact (hd k θ x z hroot hz).mul
      (((partialJ b (cyclicL k)).mul (partialJ c (cyclicR k))).sub
        ((partialJ b (cyclicR k)).mul (partialJ c (cyclicL k)))))
  have expand (p) (hp : OnRoot r p) : v a p * (C.J p).det = ∑ k, V k p := by
    simp only [V,sum_add_distrib,← Finset.mul_sum,minor_closed C b c p hp,mul_zero,add_zero]
    exact (cofactor_contraction _ a (fun j => v j p)).symm
  have eq (θ : Phase) : trace r (fun p => v a p * (C.J p).det) θ =
      ∑ k, rootTrace (torusCoefficients r θ) (fun u => V k (θ,u)) := by
    calc
      _ = trace r (fun p => ∑ k, V k p) θ := trace_congr reg (fun u hu => expand _ hu)
      _ = _ := by unfold trace rootTrace; rw [Finset.sum_comm]
  simp_rw [eq]
  exact hzero

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Evaluation can be an arbitrary extension off the cover. Its ring laws are
required only at points that contribute to the integral. -/
structure Evaluation {r} (C : Chart r) (D : Fin 3 → Derivation ℂ A A) where
  val : A → Value
  atRoot : ∀ p, OnRoot r p → ∃ φ : A →ₐ[ℂ] ℂ, ∀ f, val f p = φ f
  regular : ∀ f, RegularAtRoots r (val f)
  gradient : ∀ f, HasSheetGradient r (val f) (fun k p => ∑ j, val (D j f) p*C.J p j k)

private theorem det_regular {r} (C : Chart r) : RegularAtRoots r (fun p => (C.J p).det) := by
  intro p hp
  simp only [Matrix.det_fin_three]
  repeat' first | exact C.continuous_J _ _ _ hp | apply ContinuousAt.add |
    apply ContinuousAt.sub | apply ContinuousAt.mul

noncomputable def closedPeriod {r} (reg : TorusComponents.IsRegular r) (C : Chart r)
    (D : Fin 3 → Derivation ℂ A A) (E : Evaluation C D)
    (t : Aˣ) (hx : D 0 (t:A)=0) (hy : D 1 (t:A)=0) (ht : D 2 (t:A)=t) :
    Mellin.ClosedPeriod ℂ A where
  t := t
  dx := D 0
  dy := D 1
  theta := D 2
  dx_t := hx
  dy_t := hy
  theta_t := ht
  integrate := {
    toFun := fun f => ∫ θ, trace r (fun p => E.val f p*(C.J p).det) θ ∂torusMeasure
    map_add' := by
      intro f g
      have eq (θ) : trace r (fun p => E.val (f+g) p*(C.J p).det) θ =
          trace r (fun p => E.val f p*(C.J p).det) θ + trace r (fun p => E.val g p*(C.J p).det) θ := by
        calc
          _ = trace r (fun p => E.val f p*(C.J p).det+E.val g p*(C.J p).det) θ := by
            apply trace_congr reg
            intro u hu
            obtain ⟨φ,hφ⟩ := E.atRoot _ hu
            simp only [hφ,map_add,add_mul]
          _ = _ := by simp only [trace,rootTrace,Finset.sum_add_distrib]
      simp_rw [eq]
      apply integral_add <;> apply Continuous.integrable_of_hasCompactSupport
        <;> first | exact trace_continuous reg _ (fun p hp => (E.regular _ p hp).mul (det_regular C p hp))
                  | exact HasCompactSupport.of_compactSpace _
    map_smul' := by
      intro c f
      have eq (θ) : trace r (fun p => E.val (c • f) p*(C.J p).det) θ =
          c * trace r (fun p => E.val f p*(C.J p).det) θ := by
        calc
          _ = trace r (fun p => c*(E.val f p*(C.J p).det)) θ := by
            apply trace_congr reg
            intro u hu
            obtain ⟨φ,hφ⟩ := E.atRoot _ hu
            simp only [hφ,map_smul,smul_eq_mul,mul_assoc]
          _ = _ := by simp only [trace,rootTrace,Finset.mul_sum]
      simp only [eq,RingHom.id_apply,smul_eq_mul,integral_const_mul] }
  stokes_x f := stokes reg C _ _ (E.regular f) (fun j => E.regular (D j f)) (E.gradient f) 0
  stokes_y f := stokes reg C _ _ (E.regular f) (fun j => E.regular (D j f)) (E.gradient f) 1
  stokes_theta f := stokes reg C _ _ (E.regular f) (fun j => E.regular (D j f)) (E.gradient f) 2

/-- The literal single-root spectral component equals the normalized Mellin
moment as soon as the chart and its evaluation agree on the four sheets. -/
theorem component_moment {r} (prod : ∏ i, r i=1) (reg : TorusComponents.IsRegular r)
    (hv : ∀ θ, Type4Chart.colorVand (torusWeights r θ) ≠ 0)
    (C : Chart r) (D : Fin 3 → Derivation ℂ A A) (E : Evaluation C D)
    (t : Aˣ) (hx : D 0 (t:A)=0) (hy : D 1 (t:A)=0) (ht : D 2 (t:A)=t)
    (f : A) (hJ : ∀ p, OnRoot r p → C.J p = Type4.angleMatrix (torusWeights r p.1) p.2)
    (htv : ∀ p, OnRoot r p → E.val (t:A) p = Type4Chart.chartT p.2)
    (hfv : ∀ p, OnRoot r p → E.val f p = Type4.ellipticWeight (torusWeights r p.1) 0 p.2)
    (n : ℕ) : TorusComponents.component r 0 (n+1) =
        ((1/24:ℂ)/(4*Type4.angularFactor^3)) *
          Mellin.moment (closedPeriod reg C D E t hx hy ht) ((n+1:ℕ):ℤ) f := by
  let exponent : ℤ := -((n+1:ℕ):ℤ)
  let g : A := (↑(t^exponent):A) * f
  let d := 4*Type4.angularFactor^3
  have hev (p : Point) (h : OnRoot r p) :
      E.val g p = Type4.ellipticWeight (torusWeights r p.1) (n+1) p.2 := by
    obtain ⟨φ,he⟩ := E.atRoot p h
    have hu : φ (↑(t^exponent):A) = (φ (t:A))^exponent := by
      calc
        _ = ((Units.map φ.toMonoidHom (t^exponent) : ℂˣ):ℂ) := rfl
        _ = _ := by rw [map_zpow,Units.val_zpow_eq_zpow_val]; rfl
    have ht' := (he _).symm.trans (htv p h)
    have hf' := (he _).symm.trans (hfv p h)
    rw [he]
    dsimp only [g]
    rw [map_mul,hu,ht',hf']
    simp only [exponent,zpow_neg,zpow_natCast]
    simp [Type4.ellipticWeight,div_eq_mul_inv,mul_comm]
  have htrace (θ : Phase) :
      rootTrace (e2 (torusWeights r θ),e3 (torusWeights r θ))
        (fun u => (Type4.angleMatrix (torusWeights r θ) u).det *
          Type4.ellipticWeight (torusWeights r θ) (n+1) u / d) =
      d⁻¹ * trace r (fun p => E.val g p*(C.J p).det) θ := by
    calc
      _ = trace r (fun p => d⁻¹*(E.val g p*(C.J p).det)) θ := by
        apply trace_congr reg (f := fun p => (Type4.angleMatrix (torusWeights r p.1) p.2).det *
          Type4.ellipticWeight (torusWeights r p.1) (n+1) p.2 / d)
        intro u h
        rw [hev _ h,hJ _ h]
        dsimp
        ring
      _ = _ := by simp only [trace,rootTrace,Finset.mul_sum]
  rw [Type4.component_angular r prod reg hv n]
  calc
    _ = (1/24:ℂ) * ∫ θ, d⁻¹ * trace r (fun p => E.val g p*(C.J p).det) θ ∂torusMeasure := by
      congr 1
      apply integral_congr_ae
      filter_upwards with θ
      exact htrace θ
    _ = _ := by
      rw [integral_const_mul]
      let I := ∫ θ, trace r (fun p => E.val g p*(C.J p).det) θ ∂torusMeasure
      change (1/24:ℂ) * (d⁻¹ * I) = ((1/24:ℂ)/d) * I
      ring

end P10_A264947.TracePullback