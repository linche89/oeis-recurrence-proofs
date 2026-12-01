import P10_A264947.Type211AngularCoordinates
import P10_A264947.Type4ClosedChart
import P10_A264947.Type211TorusPairs

namespace P10_A264947.Type211
open RowSpectrum RegularSpectrum TracePullback
noncomputable section

abbrev PairPoint := Phase × ℂ × ℂ
abbrev PairValue := PairPoint → ℂ

def OnPair (r : Fin 4 → ℂ) (p : PairPoint) :=
  OnRoot r (p.1,p.2.1) ∧ OnRoot r (p.1,p.2.2) ∧ p.2.1≠p.2.2

def RegularPair (r : Fin 4 → ℂ) (f : PairValue) :=
  ∀ p, OnPair r p → ContinuousAt f p

def PairGradient (r : Fin 4 → ℂ) (f : PairValue) (g : Fin 3 → PairValue) :=
  ∀ k θ x (u v : ℝ → ℂ),
    let η := fun s => angleShift k s + θ
    let w := torusWeights r (η x)
    OnPair r (η x,u x,v x) →
    HasDerivAt u (Type4.rootSpeed w (u x) k) x → HasDerivAt v (Type4.rootSpeed w (v x) k) x →
      HasDerivAt (fun s => f (η s,u s,v s)) (g k (η x,u x,v x)) x

structure PairFirst (r : Fin 4 → ℂ) where
  val : PairValue
  d : Fin 3 → PairValue
  regular : RegularPair r val
  regular_d : ∀ i, RegularPair r (d i)
  gradient : PairGradient r val d

namespace PairFirst
variable {r : Fin 4 → ℂ}

def left (f : First r) : PairFirst r where
  val p := f.val (p.1,p.2.1)
  d i p := f.d i (p.1,p.2.1)
  regular p h := ContinuousAt.comp (f := fun q : PairPoint => (q.1,q.2.1)) (x := p)
    (f.regular _ h.1) (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  regular_d i p h := ContinuousAt.comp (f := fun q : PairPoint => (q.1,q.2.1)) (x := p)
    (f.regular_d i _ h.1) (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  gradient k θ x u _ h hu _ := f.gradient k θ x u h.1 hu

def right (f : First r) : PairFirst r where
  val p := f.val (p.1,p.2.2)
  d i p := f.d i (p.1,p.2.2)
  regular p h := ContinuousAt.comp (f := fun q : PairPoint => (q.1,q.2.2)) (x := p)
    (f.regular _ h.2.1) (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  regular_d i p h := ContinuousAt.comp (f := fun q : PairPoint => (q.1,q.2.2)) (x := p)
    (f.regular_d i _ h.2.1) (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  gradient k θ x _ v h _ hv := f.gradient k θ x v h.2.1 hv

def sub (f g : PairFirst r) : PairFirst r where
  val p := f.val p-g.val p
  d i p := f.d i p-g.d i p
  regular p h := (f.regular p h).sub (g.regular p h)
  regular_d i p h := (f.regular_d i p h).sub (g.regular_d i p h)
  gradient k θ x u v h hu hv := (f.gradient k θ x u v h hu hv).sub (g.gradient k θ x u v h hu hv)
end PairFirst

structure PairForm (r : Fin 4 → ℂ) where
  v : Fin 3 → PairFirst r
  closed : ∀ i k p, OnPair r p → (v i).d k p=(v k).d i p

private def leftForm {r} (f : Second r) : PairForm r where
  v i := PairFirst.left (f.partials i)
  closed i k p hp := f.symmetric i k _ hp.1

private def logSlope {r} (f : Second r) (nz : ∀ p, OnRoot r p → f.first.val p≠0) (i : Fin 3) :=
  (f.partials i).mul (f.first.inv nz)

private theorem logClosed {r} (f : Second r) (nz : ∀ p, OnRoot r p → f.first.val p≠0)
    (i k : Fin 3) (p : Point) (hr : OnRoot r p) :
    (logSlope f nz i).d k p = (logSlope f nz k).d i p := by
  simp only [logSlope,First.mul,First.inv,f.first_eq,f.symmetric i k p hr]
  ring

private def ratioForm {r} (f : Second r) (nz : ∀ p, OnRoot r p → f.first.val p≠0) : PairForm r where
  v i := (PairFirst.right (logSlope f nz i)).sub (PairFirst.left (logSlope f nz i))
  closed i k p hp := by
    dsimp only [PairFirst.sub,PairFirst.left,PairFirst.right]
    rw [logClosed f nz i k _ hp.2.1,logClosed f nz i k _ hp.1]

/-- The globally meaningful pullbacks dX,dz,dr/r on the marked-pair cover,
with continuous and symmetric angular partial derivatives on every sheet. -/
def angularForms {r : Fin 4 → ℂ} (reg : TorusComponents.IsRegular r) : Fin 3 → PairForm r :=
  let U := rootSecond reg
  let V := U.inv (fun _ hr => root_ne_zero hr)
  let W := V.mul V
  ![leftForm ((elementaryA r).mul V),leftForm (W.mul W),ratioForm U (fun _ hr => root_ne_zero hr)]

theorem angularForms_matrix {r : Fin 4 → ℂ} (reg : TorusComponents.IsRegular r)
    (p : PairPoint) (hp : OnPair r p) :
    (fun a k => ((angularForms reg a).v k).val p) =
        angleMatrix (torusWeights r p.1) p.2.1 p.2.2 := by
  let U := rootSecond reg
  let V := U.inv (fun _ hr => root_ne_zero hr)
  let W := V.mul V
  let X := (elementaryA r).mul V
  let Z := W.mul W
  have hu : p.2.1≠0 := root_ne_zero hp.1
  have hv : p.2.2≠0 := root_ne_zero hp.2.1
  funext a k
  fin_cases a
  · change (X.partials k).val (p.1,p.2.1) =
      (e1Velocity k (torusWeights r p.1)-e1 (torusWeights r p.1)/p.2.1*
      Type4.rootSpeed (torusWeights r p.1) p.2.1 k)/p.2.1
    rw [← X.first_eq]
    dsimp only [X,V,U,Second.mul,Second.inv,First.mul,First.inv,rootFirst,rootSecond]
    rw [elementaryA_val,elementaryA_d]
    field_simp [hu] <;> ring
  · change (Z.partials k).val (p.1,p.2.1) =
      -4*(1/p.2.1^4)*Type4.rootSpeed (torusWeights r p.1) p.2.1 k/p.2.1
    rw [← Z.first_eq]
    dsimp only [Z,W,V,U,Second.mul,Second.inv,First.mul,First.inv,rootFirst,rootSecond]
    field_simp [hu] <;> ring
  · change (logSlope U _ k).val (p.1,p.2.2) - (logSlope U _ k).val (p.1,p.2.1) = _
    simp only [logSlope,First.mul,First.inv,← U.first_eq]
    change Type4.rootSpeed (torusWeights r p.1) p.2.2 k*p.2.2⁻¹ -
      Type4.rootSpeed (torusWeights r p.1) p.2.1 k*p.2.1⁻¹ =
        (Type4.rootSpeed (torusWeights r p.1) p.2.2 k -
         (p.2.2/p.2.1)*Type4.rootSpeed (torusWeights r p.1) p.2.1 k)/((p.2.2/p.2.1)*p.2.1)
    field_simp [hu,hv] <;> ring

end
end P10_A264947.Type211
