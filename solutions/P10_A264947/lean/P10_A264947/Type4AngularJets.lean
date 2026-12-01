import P10_A264947.SheetJets

/-! Angular derivatives of the elementary symmetric functions on the original
torus. Each color character has a symmetric, explicit second derivative. -/
namespace P10_A264947.TracePullback

open RowSpectrum RegularSpectrum Finset
noncomputable section

private def freq (i : Fin 3) (j : Fin 4) : ℂ := 2*Real.pi*Complex.I*(angleFrequency i j : ℂ)

private def colorFirst (r : Fin 4 → ℂ) (j : Fin 4) : First r where
  val p := torusWeights r p.1 j
  d i p := freq i j * torusWeights r p.1 j
  regular p _ := ((continuous_apply j).comp (continuous_torusWeights r) |>.comp continuous_fst).continuousAt
  regular_d i p _ := continuousAt_const.mul ((((continuous_apply j).comp (continuous_torusWeights r)).comp continuous_fst).continuousAt)
  gradient i θ x z _ _ := hasDerivAt_weight_angle r θ i j x

private def color (r : Fin 4 → ℂ) (j : Fin 4) : Second r where
  first := colorFirst r j
  partials i := (First.const (freq i j)).mul (colorFirst r j)
  first_eq _ _ := rfl
  symmetric i k p _ := by dsimp [First.const,First.mul,colorFirst]; ring

def elementaryA (r : Fin 4 → ℂ) : Second r :=
  (((color r 0).add (color r 1)).add (color r 2)).add (color r 3)

def elementaryE (r : Fin 4 → ℂ) : Second r :=
  let a := color r 0
  let b := color r 1
  let c := color r 2
  let d := color r 3
  (((((a.mul b).add (a.mul c)).add (a.mul d)).add (b.mul c)).add (b.mul d)).add (c.mul d)

def elementaryF (r : Fin 4 → ℂ) : Second r :=
  let a := color r 0
  let b := color r 1
  let c := color r 2
  let d := color r 3
  (((((a.mul b).mul c).add ((a.mul b).mul d)).add ((a.mul c).mul d))).add ((b.mul c).mul d)

@[simp] theorem elementaryA_val (r) (p : Point) :
    (elementaryA r).first.val p = e1 (torusWeights r p.1) := rfl
@[simp] theorem elementaryE_val (r) (p : Point) :
    (elementaryE r).first.val p = e2 (torusWeights r p.1) := rfl
@[simp] theorem elementaryF_val (r) (p : Point) :
    (elementaryF r).first.val p = e3 (torusWeights r p.1) := rfl

private theorem e1_explicit (w : Fin 4 → ℂ) : e1 w=w 0+w 1+w 2+w 3 := rfl

@[simp] theorem elementaryA_d (r) (i : Fin 3) (p : Point) :
    (elementaryA r).first.d i p = e1Velocity i (torusWeights r p.1) := by
  simp [elementaryA,Second.add,First.add,color,colorFirst,
    e1Velocity,Fin.sum_univ_four,angleVelocity,freq]

@[simp] theorem elementaryE_d (r) (i : Fin 3) (p : Point) :
    (elementaryE r).first.d i p = e2Velocity i (torusWeights r p.1) := by
  simp only [elementaryE,Second.add,Second.mul,First.mul,First.add,color,colorFirst,
    e2Velocity,Fin.sum_univ_four,angleVelocity,freq,e1_explicit]
  ring

@[simp] theorem elementaryF_d (r) (i : Fin 3) (p : Point) :
    (elementaryF r).first.d i p = e3Velocity i (torusWeights r p.1) := by
  simp only [elementaryF,Second.add,Second.mul,First.mul,First.add,color,colorFirst,
    e3Velocity,Fin.sum_univ_four,angleVelocity,freq,e1_explicit,e2]
  ring

end
end P10_A264947.TracePullback
