import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! Polynomial expressions in the three local coordinates of the type-4
elliptic chart. A rectangular grid over the integers certifies an identity
at every specialization in a characteristic-zero integral domain. -/
namespace P10_A264947.Grid
open Polynomial

inductive Axis | X | y | t deriving DecidableEq, Inhabited

def coords {R : Type*} (x y t : R) : Axis → R
  | .X => x | .y => y | .t => t

inductive Expr
  | const (a : ℤ)
  | var (a : Axis)
  | add (p q : Expr)
  | mul (p q : Expr)
  | neg (p : Expr)
  | pow (p : Expr) (n : ℕ)
  deriving Inhabited

namespace Expr

def eval {R : Type*} [CommRing R] (v : Axis → R) : Expr → R
  | .const a => a
  | .var a => v a
  | .add p q => eval v p + eval v q
  | .mul p q => eval v p * eval v q
  | .neg p => -eval v p
  | .pow p n => eval v p ^ n

def bound (a : Axis) : Expr → ℕ
  | .const _ => 0
  | .var b => if b = a then 1 else 0
  | .add p q => max (bound a p) (bound a q)
  | .mul p q => bound a p + bound a q
  | .neg p => bound a p
  | .pow p n => bound a p * n

def differentiate (a : Axis) : Expr → Expr
  | .const _ => .const 0
  | .var b => .const (if b = a then 1 else 0)
  | .add p q => .add (differentiate a p) (differentiate a q)
  | .mul p q => .add (.mul p (differentiate a q)) (.mul q (differentiate a p))
  | .neg p => .neg (differentiate a p)
  | .pow p n => .mul (.mul (.const n) (.pow p (n-1))) (differentiate a p)

theorem map_eval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Axis → R)
    (p : Expr) : f (p.eval v) = p.eval (fun i => f (v i)) := by
  induction p <;> simp [eval, *]

theorem deriv_eval {R : Type*} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)
    (v : Axis → R) (a : Axis) (hv : ∀ j, D (v j) = if j = a then 1 else 0)
    (p : Expr) : D (p.eval v) = (p.differentiate a).eval v := by
  induction p with
  | const c => simp [eval, differentiate]
  | var b => by_cases h : b = a <;> simp [eval, differentiate, hv, h]
  | add p q hp hq => simp [eval, differentiate, hp, hq]
  | neg p hp => simp [eval, differentiate, hp]
  | mul p q hp hq => simp [eval, differentiate, Derivation.leibniz, hp, hq]
  | pow p n hp => simp [eval, differentiate, Derivation.leibniz_pow, hp, nsmul_eq_mul, mul_assoc]

theorem univariate_bound {R : Type*} [CommRing R] [Nontrivial R]
    (v : Axis → R[X]) (a : Axis) (h : ∀ j, (v j).natDegree ≤ if j = a then 1 else 0)
    (p : Expr) : (p.eval v).natDegree ≤ p.bound a := by
  induction p with
  | const c => simp [eval, bound]
  | var b => exact h b
  | add p q hp hq => exact (natDegree_add_le ..).trans (max_le_max hp hq)
  | neg p hp => simpa [eval,bound] using hp
  | mul p q hp hq => exact (natDegree_mul_le ..).trans (Nat.add_le_add hp hq)
  | pow p n hp =>
    exact (natDegree_pow_le ..).trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hp)

private theorem along {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (v : Axis → R) (a : Axis) (p : Expr)
    (h : ∀ i : Fin (p.bound a+1), p.eval (Function.update v a (i.val : R)) = 0) (z : R) :
    p.eval (Function.update v a z) = 0 := by
  let w : Axis → R[X] := fun j => if j = a then X else C (v j)
  have hw (b : R) : (p.eval w).eval b = p.eval (Function.update v a b) := by
    rw [← Polynomial.coe_evalRingHom, map_eval]
    congr 1
    funext j
    by_cases hj : j = a <;> simp [w, hj, Function.update]
  have hd := univariate_bound w a (by intro j; by_cases hj : j = a <;> simp [w,hj]) p
  have hz : p.eval w = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin (p.bound a+1) => (i.val : R))
    (by intro i j hij; change (i.val:R)=(j.val:R) at hij; exact Fin.ext (by exact_mod_cast hij))
    (fun i => (hw _).trans (h i)) (by simpa using Nat.lt_succ_of_le hd)
  rw [← hw, hz, Polynomial.eval_zero]

@[simp] private theorem update_X {R : Type*} (x y t z : R) :
    Function.update (coords x y t) Axis.X z = coords z y t := by
  funext k; cases k <;> simp [Function.update, coords]
@[simp] private theorem update_y {R : Type*} (x y t z : R) :
    Function.update (coords x y t) Axis.y z = coords x z t := by
  funext k; cases k <;> simp [Function.update, coords]
@[simp] private theorem update_t {R : Type*} (x y t z : R) :
    Function.update (coords x y t) Axis.t z = coords x y z := by
  funext k; cases k <;> simp [Function.update, coords]

theorem zero_of_grid {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p : Expr) (h : ∀ i : Fin (p.bound .X+1), ∀ j : Fin (p.bound .y+1),
      ∀ k : Fin (p.bound .t+1), p.eval (coords (i.val : ℤ) j.val k.val) = 0)
    (x y t : R) : p.eval (coords x y t) = 0 := by
  have samples (i : Fin (p.bound .X+1)) (j : Fin (p.bound .y+1)) (k : Fin (p.bound .t+1)) :
      p.eval (coords (i.val : R) j.val k.val) = 0 := by
    have hh := congrArg (Int.castRingHom R) (h i j k)
    rw [map_eval, map_zero] at hh
    convert hh using 2
    funext a; cases a <;> simp [coords]
  have sx (j : Fin (p.bound .y+1)) (k : Fin (p.bound .t+1)) :
      p.eval (coords x (j.val:R) k.val) = 0 := by
    simpa using along (coords (0:R) j.val k.val) .X p (by simpa using fun i => samples i j k) x
  have sy (k : Fin (p.bound .t+1)) :
      p.eval (coords x y (k.val:R)) = 0 := by
    simpa using along (coords x 0 (k.val:R)) .y p (by simpa using fun j => sx j k) y
  simpa using along (coords x y 0) .t p (by simpa using sy) t

end Expr
end P10_A264947.Grid
