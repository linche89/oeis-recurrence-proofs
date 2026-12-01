import P10_A264947.QuadraticChartDomain
import P10_A264947.Type211TorusPeriod

namespace P10_A264947.QuadraticChart
open Type4.RationalChart Type211 Finset
noncomputable section

/-- The first two forms use ordinary coordinates, the third d(log t). -/
def pairSpeeds {r : Fin 4 → ℂ} (forms : Fin 3 → PairForm r)
    (q : PairPoint → Fin 3 → ℂ) (p : PairPoint) (k : Fin 3) : Fin 3 → ℂ :=
  ![formMatrix forms p 0 k,formMatrix forms p 1 k,q p 2*formMatrix forms p 2 k]

/-- A real contour parametrization of a quadratic chart, with the chosen
signed branch of its discriminant on ordered pairs of distinct roots. -/
structure PairChart (r : Fin 4 → ℂ) (δ : F) (forms : Fin 3 → PairForm r) where
  point : PairPoint → Fin 3 → ℂ
  root : PairValue
  discr : ∀ p, OnPair r p → HasValue (point p) δ ((root p)^2)
  root_ne : ∀ p, OnPair r p → root p≠0
  point_cont : ∀ p, OnPair r p → ContinuousAt point p
  root_cont : RegularPair r root
  point_grad : ∀ j, PairGradient r (fun p => point p j) (fun k p => pairSpeeds forms point p k j)
  root_grad : PairGradient r root (fun k p =>
    (∑ j,valueAt (point p) (parameterDeriv j δ)*pairSpeeds forms point p k j)/(2*root p))

variable {r : Fin 4 → ℂ} {δ : F} {forms : Fin 3 → PairForm r}

def PairChart.domain (C : PairChart r δ forms) : Domain {p // OnPair r p} δ where
  point p := C.point p.val
  root p := C.root p.val
  value p := C.discr p.val p.property
  root_ne p := C.root_ne p.val p.property

def PairChart.value (C : PairChart r δ forms) (f : C.domain.algebra) : PairValue :=
  fun p => sheetValue (C.point p) (C.root p) f.val

theorem PairChart.value_at (C : PairChart r δ forms) (p : PairPoint) (hp : OnPair r p)
    (f : C.domain.algebra) : C.value f p=C.domain.evaluation ⟨p,hp⟩ f := rfl

theorem PairChart.value_regular (C : PairChart r δ forms) (f : C.domain.algebra) :
    RegularPair r (C.value f) := by
  intro p hp
  obtain ⟨hr,hi⟩ := (C.domain.mem f.val).mp f.property ⟨p,hp⟩
  exact sheetValue_continuousAt C.point C.root p f.val hr hi (C.point_cont p hp) (C.root_cont p hp)

theorem PairChart.ordinary_gradient (C : PairChart r δ forms) (nz : δ≠0) (f : C.domain.algebra) :
    PairGradient r (C.value f) (fun k p => ∑ j,C.value (C.domain.partial nz j f) p*pairSpeeds forms C.point p k j) := by
  intro k θ x u v
  dsimp only
  intro hp hu hv
  let path : ℝ → PairPoint := fun t => (angleShift k t+θ,u t,v t)
  let p := path x
  have hpair : OnPair r p := hp
  obtain ⟨hr,hi⟩ := (C.domain.mem f.val).mp f.property ⟨p,hpair⟩
  exact sheetValue_derivative (fun t => C.point (path t)) (pairSpeeds forms C.point p k)
    (fun t => C.root (path t)) x nz (C.root_ne p hpair) (C.discr p hpair) f.val hr hi
    (fun j => C.point_grad j k θ x u v hp hu hv) (C.root_grad k θ x u v hp hu hv)

end
end P10_A264947.QuadraticChart
