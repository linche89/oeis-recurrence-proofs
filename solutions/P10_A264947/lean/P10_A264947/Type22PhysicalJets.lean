import P10_A264947.Type211AngularForms

namespace P10_A264947.Type211
open TracePullback
noncomputable section
variable {r : Fin 4 → ℂ}

namespace PairFirst

def add (f g : PairFirst r) : PairFirst r where
  val p := f.val p + g.val p
  d k p := f.d k p + g.d k p
  regular p h := (f.regular p h).add (g.regular p h)
  regular_d k p h := (f.regular_d k p h).add (g.regular_d k p h)
  gradient k θ x u v h du dv := (f.gradient k θ x u v h du dv).add (g.gradient k θ x u v h du dv)

def mul (f g : PairFirst r) : PairFirst r where
  val p := f.val p * g.val p
  d k p := f.d k p * g.val p + f.val p * g.d k p
  regular p h := (f.regular p h).mul (g.regular p h)
  regular_d k p h := ((f.regular_d k p h).mul (g.regular p h)).add ((f.regular p h).mul (g.regular_d k p h))
  gradient k θ x u v h du dv := (f.gradient k θ x u v h du dv).mul (g.gradient k θ x u v h du dv)

def neg (f : PairFirst r) : PairFirst r where
  val p := -f.val p
  d k p := -f.d k p
  regular p h := (f.regular p h).neg
  regular_d k p h := (f.regular_d k p h).neg
  gradient k θ x u v h du dv := (f.gradient k θ x u v h du dv).neg

def inv (f : PairFirst r) (nz : ∀ p, OnPair r p → f.val p≠0) : PairFirst r where
  val p := (f.val p)⁻¹
  d k p := -(f.d k p)/(f.val p)^2
  regular p h := (f.regular p h).inv₀ (nz p h)
  regular_d k p h := (f.regular_d k p h).neg.div ((f.regular p h).pow 2) (pow_ne_zero _ (nz p h))
  gradient k θ x u v h du dv := by
    convert (f.gradient k θ x u v h du dv).inv (nz _ h) using 1 <;> rfl

end PairFirst

/-- Second angular derivatives of a function of both marked roots, with
symmetric mixed partials on their ordered-pair cover. -/
structure PairSecond (r : Fin 4 → ℂ) where
  first : PairFirst r
  partials : Fin 3 → PairFirst r
  first_eq : ∀ i p, first.d i p = (partials i).val p
  symmetric : ∀ i j p, OnPair r p → (partials i).d j p = (partials j).d i p

namespace PairSecond

def left (f : Second r) : PairSecond r where
  first := PairFirst.left f.first
  partials i := PairFirst.left (f.partials i)
  first_eq i p := f.first_eq i (p.1,p.2.1)
  symmetric i j p h := f.symmetric i j _ h.1

def right (f : Second r) : PairSecond r where
  first := PairFirst.right f.first
  partials i := PairFirst.right (f.partials i)
  first_eq i p := f.first_eq i (p.1,p.2.2)
  symmetric i j p h := f.symmetric i j _ h.2.1

def add (f g : PairSecond r) : PairSecond r where
  first := f.first.add g.first
  partials i := (f.partials i).add (g.partials i)
  first_eq i p := by simp only [PairFirst.add,f.first_eq,g.first_eq]
  symmetric i j p h := by simp only [PairFirst.add,f.symmetric i j p h,g.symmetric i j p h]

def mul (f g : PairSecond r) : PairSecond r where
  first := f.first.mul g.first
  partials i := ((f.partials i).mul g.first).add (f.first.mul (g.partials i))
  first_eq i p := by simp only [PairFirst.add,PairFirst.mul,f.first_eq,g.first_eq]
  symmetric i j p h := by
    simp only [PairFirst.add,PairFirst.mul,f.first_eq,g.first_eq,f.symmetric i j p h,g.symmetric i j p h]
    ring

def inv (f : PairSecond r) (nz : ∀ p, OnPair r p → f.first.val p≠0) : PairSecond r where
  first := f.first.inv nz
  partials i := (f.partials i).neg.mul ((f.first.inv nz).mul (f.first.inv nz))
  first_eq i p := by simp only [PairFirst.mul,PairFirst.neg,PairFirst.inv,f.first_eq]; ring
  symmetric i j p h := by
    simp only [PairFirst.mul,PairFirst.neg,PairFirst.inv,f.first_eq,f.symmetric i j p h]
    ring

def differential (f : PairSecond r) : PairForm r := ⟨f.partials,f.symmetric⟩

def logDifferential (f : PairSecond r) (nz : ∀ p, OnPair r p → f.first.val p≠0) : PairForm r where
  v i := (f.partials i).mul (f.first.inv nz)
  closed i j p h := by
    simp only [PairFirst.mul,PairFirst.inv,f.first_eq,f.symmetric i j p h]
    ring

end PairSecond
end
end P10_A264947.Type211
