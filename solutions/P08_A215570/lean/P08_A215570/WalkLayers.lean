import WeightedWalk

namespace P08

open Finset

def step4 : Fin 4 → ℤ := ![2,1,-1,-2]

def step5 (v : Fin 5) : ℤ := 2 - (v : ℤ)

/-- X marks a flat step; the four coefficient variables mark the other steps. -/
noncomputable def fiveMark : Fin 5 → Polynomial (MvPolynomial (Fin 4) ℕ) :=
  ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.X,
    Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3)]

noncomputable def fourStepLayer : ℕ → ℤ → MvPolynomial (Fin 4) ℕ :=
  WeightedWalk.layer step4 MvPolynomial.X

noncomputable def fiveStepLayer : ℕ → ℤ → Polynomial (MvPolynomial (Fin 4) ℕ) :=
  WeightedWalk.layer step5 fiveMark

theorem fourStepLayer_zero (h : ℤ) : fourStepLayer 0 h = if h = 0 then 1 else 0 := rfl

theorem fiveStepLayer_zero (h : ℤ) : fiveStepLayer 0 h = if h = 0 then 1 else 0 := rfl

theorem fourStepLayer_neg (L : ℕ) (h : ℤ) (hh : h < 0) : fourStepLayer L h = 0 :=
  WeightedWalk.layer_neg _ _ _ _ hh

theorem fiveStepLayer_neg (L : ℕ) (h : ℤ) (hh : h < 0) : fiveStepLayer L h = 0 :=
  WeightedWalk.layer_neg _ _ _ _ hh

theorem fourStepLayer_succ (L : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    fourStepLayer (L+1) h =
      ∑ v : Fin 4, fourStepLayer L (h-step4 v) * MvPolynomial.X v := by
  change (if h < 0 then _ else _) = _
  rw [if_neg hh.not_gt]
  rfl

theorem fiveStepLayer_succ (L : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    fiveStepLayer (L+1) h = (∑ v : Fin 4,
      fiveStepLayer L (h-step4 v) * Polynomial.C (MvPolynomial.X v)) +
      fiveStepLayer L h * Polynomial.X := by
  change (if h < 0 then 0 else ∑ v, fiveStepLayer L (h-step5 v) * fiveMark v) = _
  rw [if_neg hh.not_gt]
  simp [Fin.sum_univ_succ, step4, step5, fiveMark]
  ring

end P08
