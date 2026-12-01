import P10_A264947.TracePullback

/-! First and second angular derivatives of scalar expressions on the four
simple sheets. Inversion only uses nonvanishing along the integration torus. -/
namespace P10_A264947.TracePullback

noncomputable section
variable {r : Fin 4 → ℂ}

/-- A scalar formula with its three first angular derivatives. -/
structure First (r : Fin 4 → ℂ) where
  val : Value
  d : Fin 3 → Value
  regular : RegularAtRoots r val
  regular_d : ∀ i, RegularAtRoots r (d i)
  gradient : HasSheetGradient r val d

namespace First

def const (c : ℂ) : First r where
  val _ := c
  d _ _ := 0
  regular _ _ := continuousAt_const
  regular_d _ _ _ := continuousAt_const
  gradient _ _ _ _ _ _ := hasDerivAt_const _ _

def add (f g : First r) : First r where
  val p := f.val p + g.val p
  d i p := f.d i p + g.d i p
  regular p h := (f.regular p h).add (g.regular p h)
  regular_d i p h := (f.regular_d i p h).add (g.regular_d i p h)
  gradient i θ x z hu hz := (f.gradient i θ x z hu hz).add (g.gradient i θ x z hu hz)

def mul (f g : First r) : First r where
  val p := f.val p * g.val p
  d i p := f.d i p*g.val p + f.val p*g.d i p
  regular p h := (f.regular p h).mul (g.regular p h)
  regular_d i p h := ((f.regular_d i p h).mul (g.regular p h)).add
    ((f.regular p h).mul (g.regular_d i p h))
  gradient i θ x z hu hz := (f.gradient i θ x z hu hz).mul (g.gradient i θ x z hu hz)

def neg (f : First r) : First r where
  val p := -f.val p
  d i p := -f.d i p
  regular p h := (f.regular p h).neg
  regular_d i p h := (f.regular_d i p h).neg
  gradient i θ x z hu hz := (f.gradient i θ x z hu hz).neg

def inv (f : First r) (hn : ∀ p, OnRoot r p → f.val p ≠ 0) : First r where
  val p := (f.val p)⁻¹
  d i p := -(f.d i p)/(f.val p)^2
  regular p h := (f.regular p h).inv₀ (hn p h)
  regular_d i p h := (f.regular_d i p h).neg.div ((f.regular p h).pow 2) (pow_ne_zero _ (hn p h))
  gradient i θ x z hu hz := by
    have h := (f.gradient i θ x z hu hz).inv (hn _ hu)
    convert h using 1 <;> rfl

end First

/-- A twice differentiable sheet expression, retaining differentiated first
partials so the Hessian can be used in the cofactor Stokes calculation. -/
structure Second (r : Fin 4 → ℂ) where
  first : First r
  partials : Fin 3 → First r
  first_eq : ∀ i p, first.d i p = (partials i).val p
  symmetric : ∀ i j p, OnRoot r p → (partials i).d j p = (partials j).d i p

namespace Second

def add (f g : Second r) : Second r where
  first := f.first.add g.first
  partials i := (f.partials i).add (g.partials i)
  first_eq i p := by simp only [First.add,f.first_eq,g.first_eq]
  symmetric i j p h := by simp only [First.add,f.symmetric i j p h,g.symmetric i j p h]

def mul (f g : Second r) : Second r where
  first := f.first.mul g.first
  partials i := ((f.partials i).mul g.first).add (f.first.mul (g.partials i))
  first_eq i p := by simp only [First.add,First.mul,f.first_eq,g.first_eq]
  symmetric i j p h := by
    simp only [First.add,First.mul,f.first_eq,g.first_eq,f.symmetric i j p h,g.symmetric i j p h]
    ring

def inv (f : Second r) (hn : ∀ p, OnRoot r p → f.first.val p ≠ 0) : Second r where
  first := f.first.inv hn
  partials i := (((f.partials i).neg).mul ((f.first.inv hn).mul (f.first.inv hn)))
  first_eq i p := by simp only [First.mul,First.neg,First.inv,f.first_eq]; ring
  symmetric i j p h := by
    simp only [First.mul,First.neg,First.inv,f.first_eq,f.symmetric i j p h]
    ring

end Second
end
end P10_A264947.TracePullback
