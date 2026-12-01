import P10_A264947.Type4RootJet

namespace P10_A264947.TracePullback
open RowSpectrum RegularSpectrum
noncomputable section
variable {r : Fin 4 → ℂ}

private structure OneForm (r : Fin 4 → ℂ) where
  v : Fin 3 → First r
  closed : ∀ i j p, OnRoot r p → (v i).d j p=(v j).d i p

private def differential (f : Second r) : OneForm r := ⟨f.partials,f.symmetric⟩

/-- A constant multiple of dU/U. Its closedness needs no single-valued
complex logarithm on the spectral cover. -/
private def logDifferential (c : ℂ) (f : Second r) (hz : ∀ p, OnRoot r p → f.first.val p ≠ 0) :
    OneForm r where
  v i := ((First.const c).mul (f.partials i)).mul (f.first.inv hz)
  closed i j p h := by
    simp only [First.mul,First.const,First.inv,f.first_eq,f.symmetric i j p h]
    ring

private def chartRows (reg : TorusComponents.IsRegular r) : Fin 3 → OneForm r :=
  let u := rootSecond reg
  let ui := u.inv (fun _ hp => root_ne_zero hp)
  ![differential ((elementaryA r).mul ui),differential ((elementaryF r).mul ((ui.mul ui).mul ui)),
    logDifferential (-4) u (fun _ hp => root_ne_zero hp)]

/-- On the actual regular torus the X, y, and dlog t rows have continuous
angular derivatives and symmetric mixed partials on every spectral sheet. -/
def type4Chart (reg : TorusComponents.IsRegular r) : Chart r where
  J p a i := ((chartRows reg a).v i).val p
  H a i k := ((chartRows reg a).v i).d k
  continuous_J a i := ((chartRows reg a).v i).regular
  continuous_H a i k := ((chartRows reg a).v i).regular_d k
  partial_J a i := ((chartRows reg a).v i).gradient
  symmetric a i k := (chartRows reg a).closed i k

theorem type4Chart_J (reg : TorusComponents.IsRegular r) (p : Point) (hp : OnRoot r p) :
    (type4Chart reg).J p = Type4.angleMatrix (torusWeights r p.1) p.2 := by
  have nz := root_ne_zero hp
  let u := rootSecond reg
  let ui := u.inv (fun _ hr => root_ne_zero hr)
  let X := (elementaryA r).mul ui
  let Y := (elementaryF r).mul ((ui.mul ui).mul ui)
  ext a i
  fin_cases a
  · change (X.partials i).val p=_
    rw [← X.first_eq]
    change X.first.d i p =
      (e1Velocity i (torusWeights r p.1)*p.2-e1 (torusWeights r p.1)*Type4.rootSpeed (torusWeights r p.1) p.2 i)/p.2^2
    dsimp only [X,ui,u,Second.mul,Second.inv,First.mul,First.inv,rootSecond,rootFirst]
    rw [elementaryA_val,elementaryA_d]
    field_simp [nz] <;> ring
  · change (Y.partials i).val p=_
    rw [← Y.first_eq]
    change Y.first.d i p =
      (e3Velocity i (torusWeights r p.1)*p.2-3*e3 (torusWeights r p.1)*Type4.rootSpeed (torusWeights r p.1) p.2 i)/p.2^4
    dsimp only [Y,ui,u,Second.mul,Second.inv,First.mul,First.inv,rootSecond,rootFirst]
    rw [elementaryF_val,elementaryF_d]
    field_simp [nz] <;> ring
  · change ((First.const (-4)).mul (u.partials i) |>.mul (u.first.inv _)).val p=_
    simp only [First.mul,First.const,First.inv,← u.first_eq]
    change (-4*Type4.rootSpeed (torusWeights r p.1) p.2 i)*p.2⁻¹ =
      -4*Type4.rootSpeed (torusWeights r p.1) p.2 i/p.2
    ring

end
end P10_A264947.TracePullback
