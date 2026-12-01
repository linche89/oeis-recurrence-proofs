import P10_A264947.Type4AngularJets

namespace P10_A264947.TracePullback
open RowSpectrum RegularSpectrum
noncomputable section
variable {r : Fin 4 → ℂ}

theorem root_ne_zero {p : Point} (hr : OnRoot r p) : p.2 ≠ 0 := by
  intro hz
  unfold OnRoot at hr
  norm_num [hz] at hr

private theorem slope_ne_zero (reg : TorusComponents.IsRegular r) {p : Point} (hr : OnRoot r p) :
    4*p.2^3-2*e2 (torusWeights r p.1)*p.2-2*e3 (torusWeights r p.1) ≠ 0 := by
  intro hz
  have eq : p.2^4=e2 (torusWeights r p.1)*p.2^2+2*e3 (torusWeights r p.1)*p.2+3 := hr
  exact reg p.1 ((bezout_root _ _ _ eq).symm.trans (by rw [hz,mul_zero]))

def rootFirst (reg : TorusComponents.IsRegular r) : First r where
  val p := p.2
  d i p := Type4.rootSpeed (torusWeights r p.1) p.2 i
  regular _ _ := continuousAt_snd
  regular_d i p hr := by
    have eu : ContinuousAt (fun q : Point => e2 (torusWeights r q.1)) p :=
      (elementaryE r).first.regular p hr
    have fu : ContinuousAt (fun q : Point => e3 (torusWeights r q.1)) p :=
      (elementaryF r).first.regular p hr
    have ei : ContinuousAt (fun q : Point => e2Velocity i (torusWeights r q.1)) p := by
      simp only [← elementaryE_d]
      exact (elementaryE r).first.regular_d i p hr
    have fi : ContinuousAt (fun q : Point => e3Velocity i (torusWeights r q.1)) p := by
      simp only [← elementaryF_d]
      exact (elementaryF r).first.regular_d i p hr
    dsimp only [Type4.rootSpeed,rootVelocity]
    have num : ContinuousAt (fun q : Point => e2Velocity i (torusWeights r q.1)*q.2^2+
        2*e3Velocity i (torusWeights r q.1)*q.2) p :=
      (ei.mul (continuousAt_snd.pow 2)).add ((continuousAt_const.mul fi).mul continuousAt_snd)
    have den : ContinuousAt (fun q : Point => 4*q.2^3-2*e2 (torusWeights r q.1)*q.2-
        2*e3 (torusWeights r q.1)) p :=
      (((continuousAt_const.mul (continuousAt_snd.pow 3)).sub
        ((continuousAt_const.mul eu).mul continuousAt_snd)).sub (continuousAt_const.mul fu))
    exact num.div den (slope_ne_zero reg hr)
  gradient _ _ _ _ _ hz := hz

private def numerator (E F : Second r) (U : First r) (i : Fin 3) : First r :=
  ((E.partials i).mul (U.mul U)).add (((First.const 2).mul (F.partials i)).mul U)

private def slope (E F : Second r) (U : First r) : First r :=
  ((((First.const 4).mul ((U.mul U).mul U)).add
    ((((First.const 2).mul E.first).mul U).neg))).add (((First.const 2).mul F.first).neg)

private theorem rootSlope_ne (reg : TorusComponents.IsRegular r) (p) (hr : OnRoot r p) :
    (slope (elementaryE r) (elementaryF r) (rootFirst reg)).val p ≠ 0 := by
  intro hz
  apply slope_ne_zero reg hr
  calc
    _ = (slope (elementaryE r) (elementaryF r) (rootFirst reg)).val p := by
      simp only [slope,First.add,First.mul,First.const,First.neg,rootFirst,elementaryE_val,elementaryF_val]
      ring
    _ = 0 := hz

private def speed (E F : Second r) (U : First r) (hn : ∀ p, OnRoot r p → (slope E F U).val p ≠ 0)
    (i : Fin 3) : First r := (numerator E F U i).mul ((slope E F U).inv hn)

private theorem speed_matches (reg : TorusComponents.IsRegular r) (i : Fin 3) (p : Point) :
    (rootFirst reg).d i p =
      (speed (elementaryE r) (elementaryF r) (rootFirst reg) (rootSlope_ne reg) i).val p := by
  simp only [rootFirst,Type4.rootSpeed,rootVelocity,speed,numerator,slope,First.add,First.mul,
    First.neg,First.inv,First.const,← (elementaryE r).first_eq,← (elementaryF r).first_eq,
    elementaryE_d,elementaryF_d,elementaryE_val,elementaryF_val]
  ring

private theorem speed_symmetric (E F : Second r) (U : First r)
    (hn : ∀ p, OnRoot r p → (slope E F U).val p ≠ 0)
    (matchU : ∀ i p, U.d i p = (speed E F U hn i).val p)
    (i k : Fin 3) (p : Point) (hr : OnRoot r p) :
    (speed E F U hn i).d k p = (speed E F U hn k).d i p := by
  have hne := hn p hr
  simp only [slope,First.add,First.neg,First.mul,First.const] at hne
  simp only [speed,First.mul,numerator,slope,First.inv,First.add,First.neg,First.const]
  rw [matchU k p,matchU i p]
  simp only [speed,First.mul,numerator,slope,First.inv,First.add,First.neg,First.const,
    E.symmetric i k p hr,F.symmetric i k p hr,E.first_eq,F.first_eq]
  generalize 4*(U.val p*U.val p*U.val p) + -(2*E.first.val p*U.val p) +
    -(2*F.first.val p) = d at hne ⊢
  field_simp [hne]
  ring

/-- The implicit quartic root has a symmetric angular Hessian on the actual
regular torus. The calculation uses only its explicit first derivative. -/
def rootSecond (reg : TorusComponents.IsRegular r) : Second r where
  first := rootFirst reg
  partials := speed (elementaryE r) (elementaryF r) (rootFirst reg) (rootSlope_ne reg)
  first_eq := speed_matches reg
  symmetric := speed_symmetric _ _ _ _ (speed_matches reg)

end
end P10_A264947.TracePullback
