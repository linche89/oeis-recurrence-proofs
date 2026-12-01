import P10_A264947.SimpleRoots

namespace P10_A264947.ColorRealization
open RowSpectrum Polynomial

/-- All four color coefficients can be prescribed over the complex numbers,
with multiplicity allowed among the four colors. -/
theorem exists_colors (A E F Z : ℂ) : ∃ w : Fin 4 → ℂ,
    e1 w=A ∧ e2 w=E ∧ e3 w=F ∧ e4 w=Z := by
  classical
  let p : ℂ[X] := X^4-C A*X^3+C E*X^2-C F*X+C Z
  have degree : p.natDegree=4 := by unfold p; compute_degree!
  have monic : p.Monic := by
    rw [Monic,leadingCoeff,degree]
    simp [p,coeff_X_pow]
  obtain ⟨a,b,c,d,roots⟩ := Multiset.card_eq_four.mp
    ((IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans degree)
  have fac := (IsAlgClosed.splits p).eq_prod_roots_of_monic monic
  rw [roots] at fac
  have value (x : ℂ) : x^4-A*x^3+E*x^2-F*x+Z=(x-a)*(x-b)*(x-c)*(x-d) := by
    have h := congrArg (Polynomial.eval x) fac
    simpa [p,mul_assoc] using h
  let w : Fin 4 → ℂ := ![a,b,c,d]
  have expansion (x : ℂ) : (e1 w-A)*x^3+(E-e2 w)*x^2+(e3 w-F)*x+(Z-e4 w)=0 := by
    have h := value x
    rw [show e1 w = a+b+c+d from rfl]
    simp [w,e2,e3,e4]
    linear_combination h
  have h0 := expansion 0
  have h1 := expansion 1
  have hn := expansion (-1)
  have h2 := expansion 2
  refine ⟨w,?_,?_,?_,?_⟩
  · linear_combination (h2-3*h1-hn+3*h0)/6
  · linear_combination -(h1+hn-2*h0)/2
  · linear_combination (h1-hn)/2-(h2-3*h1-hn+3*h0)/6
  · linear_combination -h0

end P10_A264947.ColorRealization
