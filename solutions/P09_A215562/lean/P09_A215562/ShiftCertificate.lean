import P09_A215562.Defs

/-!
The certificate file stores expanded bivariate polynomials. Here the shifts are
kept as products of their one-step numerators and denominators. All checks are
polynomial identities before evaluation at the finite summation indices.
-/

namespace P09.Telescope

open Finset PolyCert

/-- The affine factor `a*n + b*l + c`. -/
private def lin (a b c : ℚ) : P2 := [[c, a], [b]]
private def prod (ps : List P2) : P2 := ps.foldr P2.mul [[1]]
private def plus (ps : List P2) : P2 := ps.foldr P2.add []

def downNum (α : ℚ) : P2 := prod [
  lin 1 (-1) 0, lin 1 (-1) 0, lin 2 (-1) (α-1), lin 2 (-1) α,
  lin 4 (-1) 1, lin 4 (-1) 2, lin 4 (-1) 3, lin 4 (-1) 4]

def downDen (α : ℚ) : P2 := prod [
  lin 1 0 1, lin 1 0 1, lin 2 0 (α+1), lin 2 0 (α+2),
  lin 2 (-1) (-1), lin 2 (-1) (-1), lin 2 (-1) 0, lin 2 (-1) 0]

def rightNum (α : ℚ) : P2 := prod [
  lin 0 0 4, lin 4 (-1) 0, lin 1 (-1) (-1), lin 1 (-1) (-1), lin 2 (-1) (α-2)]

def rightDen : P2 := prod [lin 0 1 1, lin 0 1 3, lin 2 (-1) (-2), lin 2 (-1) (-2)]

private theorem lin_eval (a b c x y : ℚ) : (lin a b c).eval x y = a*x+b*y+c := by
  simp [lin]; ring

private theorem prod_eval (ps : List P2) (x y : ℚ) :
    (prod ps).eval x y = (ps.map fun p => p.eval x y).prod := by
  induction ps with
  | nil => simp [prod]
  | cons p ps ih => change (P2.mul p (prod ps)).eval x y = _; simp [P2.eval_mul, ih]

private theorem plus_eval (ps : List P2) (x y : ℚ) :
    (plus ps).eval x y = (ps.map fun p => p.eval x y).sum := by
  induction ps with
  | nil => simp [plus]
  | cons p ps ih => change (P2.add p (plus ps)).eval x y = _; simp [P2.eval_add, ih]

theorem downNum_eval (α m l : ℚ) : (downNum α).eval m l =
    (m-l)^2 * (2*m+α-1-l) * (2*m+α-l) *
      (4*m+1-l) * (4*m+2-l) * (4*m+3-l) * (4*m+4-l) := by
  simp [downNum, prod_eval, lin_eval]; ring

theorem downDen_eval (α m l : ℚ) : (downDen α).eval m l =
    (m+1)^2 * (2*m+α+1) * (2*m+α+2) * (2*m-1-l)^2 * (2*m-l)^2 := by
  simp [downDen, prod_eval, lin_eval]; ring

theorem rightNum_eval (α m l : ℚ) : (rightNum α).eval m l =
    4*(4*m-l)*(m-1-l)^2*(2*m+α-2-l) := by
  simp [rightNum, prod_eval, lin_eval]; ring

theorem rightDen_eval (m l : ℚ) : rightDen.eval m l =
    (l+1)*(l+3)*(2*m-2-l)^2 := by
  simp [rightDen, prod_eval, lin_eval]; ring

/-- Product at the successive row indices `n+j, ..., n+j+k-1`. -/
def segment (p : P2) (j : ℕ) : ℕ → P2
  | 0 => [[1]]
  | k+1 => P2.mul (segment p j k) (P2.shiftN p (j+k : ℕ))

@[simp] theorem segment_zero (p : P2) (j : ℕ) (x y : ℚ) : (segment p j 0).eval x y = 1 := by
  simp [segment]

theorem segment_succ (p : P2) (j k : ℕ) (x y : ℚ) :
    (segment p j (k+1)).eval x y =
      (segment p j k).eval x y * p.eval (x + (j+k : ℕ)) y := by
  simp only [segment, P2.eval_mul, P2.eval_shiftN]

private def commonDen (α : ℚ) (r : ℕ) := segment (downDen α) 0 r

def weight (m l : ℚ) : ℚ := 4*m-3-3*l

/-- Denominators before the shift j and numerators after it put every summand
over the same denominator. The linear factor converts V back to U. -/
def scaled (α : ℚ) (r j : ℕ) : P2 := prod [
  P2.shiftN (lin 4 (-3) (-3)) j, segment (downDen α) 0 j, segment (downNum α) j (r-j)]

theorem scaled_eval (α : ℚ) (r j : ℕ) (x y : ℚ) : (scaled α r j).eval x y =
    weight (x+j) y * (segment (downDen α) 0 j).eval x y * (segment (downNum α) j (r-j)).eval x y := by
  simp [scaled, prod_eval, P2.eval_shiftN, lin_eval, weight]; ring

private def sumCheck (α : ℚ) (r : ℕ) (op : List P1) (D N : P2) := sub2
  (P2.mul D (plus ((List.range op.length).map fun j => P2.mul (lift (op.getD j [])) (scaled α r j))))
  (P2.mul N (commonDen α r))

private def rightCheck (α : ℚ) (r : ℕ) (A B D : P2) := sub2
  (prod [P2.shiftN (rightNum α) r, D, P2.shiftL B 1])
  (prod [P2.shiftN rightDen r, P2.shiftL D 1, A])

/-- Pointwise versions of the two shift checks, applicable to all rational parameters. -/
def ShiftIdentities (α : ℚ) (r : ℕ) (op : List P1) (A B D N : P2) : Prop :=
  ∀ x y : ℚ,
    D.eval x y * (∑ j ∈ range op.length, (op.getD j []).eval x * (scaled α r j).eval x y) =
      N.eval x y * (segment (downDen α) 0 r).eval x y ∧
    (rightNum α).eval (x+r) y * D.eval x y * B.eval x (y+1) =
      rightDen.eval (x+r) y * D.eval x (y+1) * A.eval x y

private theorem from_checks {α r op A B D N}
    (hs : (sumCheck α r op D N).isZero = true)
    (hr : (rightCheck α r A B D).isZero = true) : ShiftIdentities α r op A B D N := by
  intro x y
  have h := P2.eval_of_isZero _ hs x y
  have t := P2.eval_of_isZero _ hr x y
  simp only [sumCheck, eval_sub2, P2.eval_mul, plus_eval, List.map_map, Function.comp_def,
    eval_lift, commonDen, sub_eq_zero] at h
  have rangeSum (k : ℕ) (f : ℕ → ℚ) : ((List.range k).map f).sum = ∑ j ∈ range k, f j := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, sum_range_succ, ih]
  rw [rangeSum] at h
  simp only [rightCheck, eval_sub2, prod_eval, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, P2.eval_shiftL, P2.eval_shiftN, sub_eq_zero] at t
  exact ⟨h, by simpa only [mul_assoc] using t⟩

theorem zeroIdentities : ShiftIdentities 0 3 Ore.Pz Zero.A Zero.B Zero.D Zero.N :=
  from_checks (by native_decide) (by native_decide)

theorem halfIdentities : ShiftIdentities (1/2) 4 Ore.Qh Half.A Half.B Half.D Half.N :=
  from_checks (by native_decide) (by native_decide)

/-- The factorizations in the integer-points lemma control the denominators,
including the endpoint at which the numerator of the summand vanishes. -/
theorem zero_regular (x y : ℚ) (hx : 0 ≤ x) (hy : y < 2*x-1) : Zero.D.eval x y ≠ 0 := by
  have factored : Zero.D.eval x y = 4*(y-2*x)*(x+2)*(x+3)*(2*x+1)*(2*x+3)*(2*x+5)*
      (y-2*x-4)*(y-2*x-3)*(y-2*x-2)*(y-2*x-1)*(y-2*x+1) := by
    norm_num [Zero.D, ofZ2, ofZ1, P2.eval, P1.eval]
    ring
  rw [factored]
  repeat' apply mul_ne_zero
  all_goals linarith

theorem half_regular (x y : ℚ) (hx : 0 ≤ x) (hy : y < 2*x-1) : Half.D.eval x y ≠ 0 := by
  have factored : Half.D.eval x y = (y-2*x)^2*(x+3)*(x+4)^2*(4*x+11)*(4*x+13)*
      (4*x+15)*(4*x+17)*(y-2*x-6)^2*(y-2*x-5)^2*(y-2*x-4)^2*(y-2*x-3)^2*
      (y-2*x-2)^2*(y-2*x-1)^2*(y-2*x+1)^2 := by
    norm_num [Half.D, ofZ2, ofZ1, P2.eval, P1.eval]
    ring
  rw [factored]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero
  all_goals linarith

theorem zero_B_at_zero (x : ℚ) : Zero.B.eval x 0 = 0 := by simp [Zero.B, ofZ2, ofZ1]
theorem half_B_at_zero (x : ℚ) : Half.B.eval x 0 = 0 := by simp [Half.B, ofZ2, ofZ1]

end P09.Telescope
