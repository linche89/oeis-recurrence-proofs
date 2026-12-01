import P10_A264947.Type211AngularForms

/-! Closed periods on the twelve-sheet cover of ordered marked roots.
All periodicity is imposed after taking the finite trace. -/
namespace P10_A264947.Type211
open RowSpectrum RegularSpectrum MeasureTheory Finset
open scoped Topology

noncomputable def pairTrace (r : Fin 4 → ℂ) (f : PairValue) (θ : Phase) : ℂ :=
  orderedPairTrace (torusCoefficients r θ) fun u v => f (θ,u,v)

theorem pairTrace_congr {r} (reg : TorusComponents.IsRegular r) {f g : PairValue} {θ : Phase}
    (h : ∀ u v, OnPair r (θ,u,v) → f (θ,u,v)=g (θ,u,v)) : pairTrace r f θ = pairTrace r g θ := by
  obtain ⟨l,hi,hr⟩ := exists_simple_roots _ _ (reg θ)
  unfold pairTrace
  rw [orderedPairTrace_eq _ l hi hr,orderedPairTrace_eq _ l hi hr]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases eq : i=j
  · simp [eq]
  · simp only [if_neg eq]
    exact h _ _ ⟨hr i,hr j,hi.ne eq⟩

theorem pairTrace_continuous {r} (reg : TorusComponents.IsRegular r) {f : PairValue}
    (hf : RegularPair r f) : Continuous (pairTrace r f) :=
  continuous_iff_continuousAt.mpr fun θ => continuousAt_orderedPairTrace _ θ
    (continuous_torusCoefficients r).continuousAt (reg θ) f (fun _ _ hu hv hne => hf _ ⟨hu,hv,hne⟩)

private theorem trace_sum {r : Fin 4 → ℂ} (F : Fin 3 → PairValue) (θ : Phase) :
    pairTrace r (fun p => ∑ i, F i p) θ = ∑ i,pairTrace r (F i) θ := by
  classical
  unfold pairTrace orderedPairTrace rootTrace
  simp_rw [show ∀ (u v : ℂ), (if u=v then 0 else ∑ i, F i (θ,u,v)) =
      ∑ i, if u=v then 0 else F i (θ,u,v) by intro u v; split_ifs <;> simp]
  let S := (spectralQuartic (torusCoefficients r θ)).roots.toFinset
  calc
    _ = ∑ u ∈ S, ∑ i : Fin 3, ∑ v ∈ S, if u=v then 0 else F i (θ,u,v) := by
      apply sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The Haar integral of the three coordinate derivatives of a marked-pair
primitive vanishes. Each derivative may depend on both branch velocities. -/
theorem integral_pair_divergence (r : Fin 4 → ℂ) (reg : TorusComponents.IsRegular r)
    (B V : Fin 3 → PairValue) (hc : ∀ k, RegularPair r (V k))
    (hd : ∀ k θ x (u v : ℝ → ℂ),
      let η := fun s => angleShift k s + θ
      let w := torusWeights r (η x)
      OnPair r (η x,u x,v x) →
      HasDerivAt u (Type4.rootSpeed w (u x) k) x → HasDerivAt v (Type4.rootSpeed w (v x) k) x →
      HasDerivAt (fun s => B k (η s,u s,v s)) (V k (η x,u x,v x)) x) :
    (∫ θ, ∑ k, pairTrace r (V k) θ ∂torusMeasure)=0 := by
  apply integral_exact_three_form (fun k => pairTrace r (B k))
  · exact fun k => pairTrace_continuous reg (hc k)
  · intro k θ x
    obtain ⟨_,he,hf⟩ := hasDerivAt_elementary_angle r θ k x
    exact hasDerivAt_orderedPairTrace he hf (reg _) (fun s u v => B k (angleShift k s+θ,u,v))
      (fun u v => V k (angleShift k x+θ,u,v)) (fun u v hu hv huv => hd k θ x u v ⟨hu,hv,huv⟩)

def formMatrix {r} (F : Fin 3 → PairForm r) (p : PairPoint) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun a i => ((F a).v i).val p

private def leftIdx : Fin 3 → Fin 3 := ![1,2,0]
private def rightIdx : Fin 3 → Fin 3 := ![2,0,1]

private def productMinor {r} (F : Fin 3 → PairForm r) (b c i j : Fin 3) (p : PairPoint) :=
  ((F b).v i).val p*((F c).v j).val p - ((F b).v j).val p*((F c).v i).val p

private def partialMinor {r} (F : Fin 3 → PairForm r) (b c k i j : Fin 3) (p : PairPoint) :=
  (((F b).v i).d k p*((F c).v j).val p+((F b).v i).val p*((F c).v j).d k p) -
  (((F b).v j).d k p*((F c).v i).val p+((F b).v j).val p*((F c).v i).d k p)

private theorem contracted {r} (F : Fin 3 → PairForm r) (p : PairPoint) (a : Fin 3) (v : Fin 3 → ℂ) :
    (∑ k, (∑ j,v j*formMatrix F p j k)*productMinor F (leftIdx a) (rightIdx a) (leftIdx k) (rightIdx k) p) =
      v a*(formMatrix F p).det := by
  fin_cases a <;> simp [Fin.sum_univ_three,productMinor,formMatrix,leftIdx,rightIdx,Matrix.det_fin_three] <;> ring

private theorem curl_zero {r} (F : Fin 3 → PairForm r) (p : PairPoint) (hp : OnPair r p) (b c : Fin 3) :
    ∑ k,partialMinor F b c k (leftIdx k) (rightIdx k) p = 0 := by
  simp only [Fin.sum_univ_three,partialMinor]
  dsimp [leftIdx,rightIdx]
  rw [(F b).closed 1 0 p hp,(F b).closed 2 0 p hp,(F b).closed 2 1 p hp,
    (F c).closed 1 0 p hp,(F c).closed 2 0 p hp,(F c).closed 2 1 p hp]
  ring

theorem pairStokes {r} (reg : TorusComponents.IsRegular r) (F : Fin 3 → PairForm r)
    (f : PairValue) (v : Fin 3 → PairValue) (hf : RegularPair r f) (hv : ∀ j, RegularPair r (v j))
    (grad : PairGradient r f (fun k p => ∑ j,v j p*formMatrix F p j k)) (a : Fin 3) :
    (∫ θ, pairTrace r (fun p => v a p*(formMatrix F p).det) θ ∂torusMeasure)=0 := by
  let b := leftIdx a
  let c := rightIdx a
  let B (k : Fin 3) (p : PairPoint) := f p*productMinor F b c (leftIdx k) (rightIdx k) p
  let V (k : Fin 3) (p : PairPoint) :=
    (∑ j,v j p*formMatrix F p j k)*productMinor F b c (leftIdx k) (rightIdx k) p +
      f p*partialMinor F b c k (leftIdx k) (rightIdx k) p
  have zero := integral_pair_divergence r reg B V (by
    intro k p hp
    dsimp only [V,productMinor,partialMinor,formMatrix,Fin.sum_univ_three]
    repeat' first | exact hf _ hp | exact hv _ _ hp | exact ((F _).v _).regular _ hp |
      exact ((F _).v _).regular_d _ _ hp | apply ContinuousAt.add | apply ContinuousAt.sub |
      apply ContinuousAt.mul
    exact continuousAt_const) (by
    intro k θ x u v'
    dsimp only
    intro hp hu hv'
    have part (j i : Fin 3) := ((F j).v i).gradient k θ x u v' hp hu hv'
    exact (grad k θ x u v' hp hu hv').mul
      (((part b (leftIdx k)).mul (part c (rightIdx k))).sub ((part b (rightIdx k)).mul (part c (leftIdx k)))))
  have eq (θ : Phase) : pairTrace r (fun p => v a p*(formMatrix F p).det) θ = ∑ k,pairTrace r (V k) θ := by
    rw [← trace_sum]
    apply pairTrace_congr reg
    intro u v' hp
    simp only [V,sum_add_distrib,← Finset.mul_sum,curl_zero F _ hp,mul_zero,add_zero]
    exact (contracted F _ a (fun j => v j (θ,u,v'))).symm
  simp_rw [eq]
  exact zero

variable {A : Type*} [CommRing A] [Algebra ℂ A]

structure PairEvaluation {r} (F : Fin 3 → PairForm r) (D : Fin 3 → Derivation ℂ A A) where
  val : A → PairValue
  atPair : ∀ p, OnPair r p → ∃ φ : A →ₐ[ℂ] ℂ, ∀ f, val f p=φ f
  regular : ∀ f, RegularPair r (val f)
  gradient : ∀ f, PairGradient r (val f) fun k p => ∑ j,val (D j f) p*formMatrix F p j k

private theorem det_regular {r} (F : Fin 3 → PairForm r) : RegularPair r (fun p => (formMatrix F p).det) := by
  intro p hp
  simp only [Matrix.det_fin_three,formMatrix]
  repeat' first | exact ((F _).v _).regular _ hp | apply ContinuousAt.add | apply ContinuousAt.sub | apply ContinuousAt.mul

private theorem trace_add {r} (f g : PairValue) (θ : Phase) :
    pairTrace r (fun p => f p+g p) θ = pairTrace r f θ+pairTrace r g θ := by
  unfold pairTrace orderedPairTrace rootTrace
  simp_rw [show ∀ u v : ℂ,(if u=v then 0 else f (θ,u,v)+g (θ,u,v)) =
      (if u=v then 0 else f (θ,u,v)) + (if u=v then 0 else g (θ,u,v)) by intro u v; split_ifs <;> simp]
  simp only [sum_add_distrib]

theorem trace_mul {r} (c : ℂ) (f : PairValue) (θ : Phase) :
    pairTrace r (fun p => c*f p) θ = c*pairTrace r f θ := by
  unfold pairTrace orderedPairTrace rootTrace
  simp_rw [show ∀ u v : ℂ,(if u=v then 0 else c*f (θ,u,v)) =
      c*(if u=v then 0 else f (θ,u,v)) by intro u v; split_ifs <;> simp]
  simp only [Finset.mul_sum]

noncomputable def pairClosedPeriod {r} (reg : TorusComponents.IsRegular r) (F : Fin 3 → PairForm r)
    (D : Fin 3 → Derivation ℂ A A) (E : PairEvaluation F D)
    (t : Aˣ) (hx : D 0 (t:A)=0) (hy : D 1 (t:A)=0) (ht : D 2 (t:A)=t) : Mellin.ClosedPeriod ℂ A where
  t := t
  dx := D 0
  dy := D 1
  theta := D 2
  dx_t := hx
  dy_t := hy
  theta_t := ht
  integrate := {
    toFun := fun f => ∫ θ, pairTrace r (fun p => E.val f p*(formMatrix F p).det) θ ∂torusMeasure
    map_add' := by
      intro f g
      have eq (θ) : pairTrace r (fun p => E.val (f+g) p*(formMatrix F p).det) θ =
          pairTrace r (fun p => E.val f p*(formMatrix F p).det) θ +
            pairTrace r (fun p => E.val g p*(formMatrix F p).det) θ := by
        rw [← trace_add]
        apply pairTrace_congr reg
        intro u v hp
        obtain ⟨φ,hφ⟩ := E.atPair _ hp
        simp only [hφ,map_add,add_mul]
      simp_rw [eq]
      apply integral_add <;> apply Continuous.integrable_of_hasCompactSupport
        <;> first | exact pairTrace_continuous reg (fun p hp => (E.regular _ p hp).mul (det_regular F p hp))
                  | exact HasCompactSupport.of_compactSpace _
    map_smul' := by
      intro c f
      have eq (θ) : pairTrace r (fun p => E.val (c • f) p*(formMatrix F p).det) θ =
          c * pairTrace r (fun p => E.val f p*(formMatrix F p).det) θ := by
        rw [← trace_mul]
        apply pairTrace_congr reg
        intro u v hp
        obtain ⟨φ,hφ⟩ := E.atPair _ hp
        simp only [hφ,map_smul,smul_eq_mul,mul_assoc]
      simp only [eq,RingHom.id_apply,smul_eq_mul,integral_const_mul] }
  stokes_x f := pairStokes reg F _ _ (E.regular f) (fun j => E.regular (D j f)) (E.gradient f) 0
  stokes_y f := pairStokes reg F _ _ (E.regular f) (fun j => E.regular (D j f)) (E.gradient f) 1
  stokes_theta f := pairStokes reg F _ _ (E.regular f) (fun j => E.regular (D j f)) (E.gradient f) 2

end P10_A264947.Type211
