import P10_A264947.PolynomialGrid
import P10_A264947.RationalPartials
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Constructing the marked square-root function field from a quartic
whose restriction to one integer line fails a necessary square identity. -/
namespace P10_A264947.QuadraticChart
open Grid Type4.RationalChart
noncomputable def chartVars : Axis → F := coords (param 0) (param 1) (param 2)

private def squareTest {A : Type*} [CommRing A] (f : A → A) : A :=
  let a := f 2+f (-2)-4*(f 1+f (-1))+6*f 0
  let b := f 2-f (-2)-2*(f 1-f (-1))
  let d := 8*(f 1-f (-1))-(f 2-f (-2))
  a*d^2-24*f 0*b^2

/-- For a quartic these three centered differences recover respectively
24, 12 and 12 times the coefficients in degrees four, three and one. -/
def squareCheck (p : Expr) (y t : ℤ) : ℤ :=
  squareTest (fun x => p.eval (coords x y t))

private theorem test_square (q : Polynomial ℂ) (degree : q.natDegree ≤ 2) :
    squareTest (fun x => (q.eval x)^2) = 0 := by
  have value (x : ℂ) : q.eval x = q.coeff 0 + q.coeff 1*x + q.coeff 2*x^2 := by
    rw [q.eval_eq_sum_range' (n := 3) (by omega)]
    simp [Finset.sum_range_succ]
  simp only [squareTest,value]
  ring

/-- A square root in the fraction field would be integral over the
polynomial ring and thus specialize to a polynomial square root. -/
theorem nonsquare (p : Expr) (y t : ℤ) (hdeg : p.bound .X ≤ 4) (test : squareCheck p y t ≠ 0) :
    ∀ z : F, z^2 ≠ p.eval chartVars := by
  intro z hz
  let v : Axis → R := coords (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
  let u := p.eval v
  have hu : algebraMap R F u = p.eval chartVars := by
    rw [show algebraMap R F u = p.eval (fun i => algebraMap R F (v i)) from p.map_eval _ _]
    congr 1
    funext i
    cases i <;> rfl
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (K := F) (x := z) (n := 2) (by decide) (by
      rw [hz, ← hu]; exact isIntegral_algebraMap)
  have eq : b^2=u := IsFractionRing.injective R F (by rw [map_pow,hb,hz,hu])
  let l : Fin 3 → Polynomial ℂ := ![Polynomial.X, Polynomial.C (y:ℂ), Polynomial.C (t:ℂ)]
  let s : R →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval l
  let w : Axis → Polynomial ℂ := coords Polynomial.X (Polynomial.C (y:ℂ)) (Polynomial.C (t:ℂ))
  have spec : (s b)^2 = p.eval w := by
    have h := congrArg s eq
    rw [map_pow,show s u = p.eval (fun i => s (v i)) from p.map_eval s.toRingHom v] at h
    convert h using 2
    funext i
    cases i <;> simp [v,w,s,l,coords]
  have hd := p.univariate_bound w .X (by intro i; cases i <;> simp [w,coords])
  rw [← spec,Polynomial.natDegree_pow] at hd
  have zero := test_square (s b) (by omega)
  have vals (x : ℂ) : ((s b).eval x)^2 = p.eval (coords x (y:ℂ) (t:ℂ)) := by
    have h := congrArg (Polynomial.evalRingHom x) spec
    rw [map_pow,p.map_eval] at h
    change ((Polynomial.evalRingHom x) (s b))^2 = _
    rw [h]
    congr 1
    funext i
    cases i <;> simp [w,coords]
  simp only [vals] at zero
  have integers (x : ℤ) : ((p.eval (coords x y t) : ℤ) : ℂ) =
      p.eval (coords (x:ℂ) (y:ℂ) (t:ℂ)) := by
    rw [show ((p.eval (coords x y t) : ℤ) : ℂ) = _ from p.map_eval (Int.castRingHom ℂ) _]
    congr 1
    funext i
    cases i <;> rfl
  apply test
  apply Int.cast_injective (α := ℂ)
  push_cast [squareCheck,squareTest,integers]
  simpa only [squareTest] using zero

end P10_A264947.QuadraticChart
