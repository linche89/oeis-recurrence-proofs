import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

/-!
# A tiny verified dense-polynomial evaluator

Univariate polynomials are coefficient lists (ascending powers) over `ℚ`;
bivariate polynomials are lists (ascending powers of the second variable `l`)
of univariate polynomials in the first variable `n`.  Every operation comes with
an evaluation lemma, so an identity between polynomial *expressions* follows
from a finite computation showing that the computed coefficient list is zero.
-/

namespace P09.PolyCert

/-- Univariate polynomial: coefficients in ascending order. -/
abbrev P1 := List ℚ

namespace P1

def eval : P1 → ℚ → ℚ
  | [], _ => 0
  | c :: cs, x => c + x * eval cs x

def add : P1 → P1 → P1
  | [], q => q
  | p@(_ :: _), [] => p
  | a :: p, b :: q => (a + b) :: add p q

def smul (c : ℚ) (p : P1) : P1 := p.map (c * ·)

def mul : P1 → P1 → P1
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

def neg (p : P1) : P1 := smul (-1) p

/-- `comp p k` represents `x ↦ p (x + k)`. -/
def comp (p : P1) (k : ℚ) : P1 := p.foldr (fun c acc => add [c] (mul [k, 1] acc)) []

def isZero (p : P1) : Bool := p.all (· == 0)

@[simp] theorem eval_nil (x : ℚ) : eval [] x = 0 := rfl
@[simp] theorem eval_cons (c : ℚ) (cs : P1) (x : ℚ) : eval (c :: cs) x = c + x * eval cs x := rfl

theorem eval_add : ∀ (p q : P1) (x : ℚ), eval (add p q) x = eval p x + eval q x
  | [], q, x => by simp [add]
  | _ :: _, [], x => by simp [add]
  | a :: p, b :: q, x => by simp [add, eval_add p q x]; ring

theorem eval_smul (c : ℚ) : ∀ (p : P1) (x : ℚ), eval (smul c p) x = c * eval p x
  | [], x => by simp [smul]
  | a :: p, x => by
      have := eval_smul c p x
      simp only [smul, List.map_cons, eval_cons] at *
      rw [this]; ring

theorem eval_mul : ∀ (p q : P1) (x : ℚ), eval (mul p q) x = eval p x * eval q x
  | [], q, x => by simp [mul]
  | a :: p, q, x => by
      simp only [mul, eval_add, eval_smul, eval_cons, eval_mul p q x]; ring

theorem eval_neg (p : P1) (x : ℚ) : eval (neg p) x = - eval p x := by
  simp [neg, eval_smul]

theorem eval_comp (p : P1) (k x : ℚ) : eval (comp p k) x = eval p (x + k) := by
  induction p with
  | nil => simp [comp]
  | cons c cs ih =>
      have h : comp (c :: cs) k = add [c] (mul [k, 1] (comp cs k)) := rfl
      rw [h, eval_add, eval_mul, ih]; simp only [eval_cons, eval_nil, P1.eval_cons, P1.eval_nil]; ring

theorem eval_of_isZero : ∀ (p : P1), isZero p = true → ∀ x, eval p x = 0
  | [], _, x => rfl
  | c :: cs, h, x => by
      simp only [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp [h.1, eval_of_isZero cs (by simpa [isZero] using h.2) x]

end P1

/-- Bivariate polynomial: ascending powers of `l`, coefficients in `ℚ[n]`. -/
abbrev P2 := List P1

namespace P2

def eval : P2 → ℚ → ℚ → ℚ
  | [], _, _ => 0
  | c :: cs, n, l => P1.eval c n + l * eval cs n l

def add : P2 → P2 → P2
  | [], q => q
  | p@(_ :: _), [] => p
  | a :: p, b :: q => P1.add a b :: add p q

def smul (c : P1) (p : P2) : P2 := p.map (P1.mul c)

def mul : P2 → P2 → P2
  | [], _ => []
  | a :: p, q => add (smul a q) ([] :: mul p q)

def neg (p : P2) : P2 := smul [-1] p

/-- `shiftL p k` represents `(n, l) ↦ p (n, l + k)`. -/
def shiftL (p : P2) (k : ℚ) : P2 := p.foldr (fun c acc => add [c] (mul [[k], [1]] acc)) []

/-- `shiftN p k` represents `(n, l) ↦ p (n + k, l)`. -/
def shiftN (p : P2) (k : ℚ) : P2 := p.map (fun c => P1.comp c k)

def isZero (p : P2) : Bool := p.all P1.isZero

@[simp] theorem eval_nil (n l : ℚ) : eval [] n l = 0 := rfl
@[simp] theorem eval_cons (c : P1) (cs : P2) (n l : ℚ) :
    eval (c :: cs) n l = P1.eval c n + l * eval cs n l := rfl

theorem eval_add : ∀ (p q : P2) (n l : ℚ), eval (add p q) n l = eval p n l + eval q n l
  | [], q, n, l => by simp [add]
  | _ :: _, [], n, l => by simp [add]
  | a :: p, b :: q, n, l => by simp [add, eval_add p q n l, P1.eval_add]; ring

theorem eval_smul (c : P1) : ∀ (p : P2) (n l : ℚ), eval (smul c p) n l = P1.eval c n * eval p n l
  | [], n, l => by simp [smul]
  | a :: p, n, l => by
      have := eval_smul c p n l
      simp only [smul, List.map_cons, eval_cons] at *
      rw [this, P1.eval_mul]; ring

theorem eval_mul : ∀ (p q : P2) (n l : ℚ), eval (mul p q) n l = eval p n l * eval q n l
  | [], q, n, l => by simp [mul]
  | a :: p, q, n, l => by
      simp only [mul, eval_add, eval_smul, eval_cons, eval_mul p q n l, P1.eval_nil]; ring

theorem eval_neg (p : P2) (n l : ℚ) : eval (neg p) n l = - eval p n l := by
  simp [neg, eval_smul]

theorem eval_shiftL (p : P2) (k n l : ℚ) : eval (shiftL p k) n l = eval p n (l + k) := by
  induction p with
  | nil => simp [shiftL]
  | cons c cs ih =>
      have h : shiftL (c :: cs) k = add [c] (mul [[k], [1]] (shiftL cs k)) := rfl
      rw [h, eval_add, eval_mul, ih]; simp only [eval_cons, eval_nil, P1.eval_cons, P1.eval_nil]; ring

theorem eval_shiftN (p : P2) (k n l : ℚ) : eval (shiftN p k) n l = eval p (n + k) l := by
  induction p with
  | nil => simp [shiftN]
  | cons c cs ih =>
      simp only [shiftN, List.map_cons, eval_cons] at *
      rw [ih, P1.eval_comp]

theorem eval_of_isZero : ∀ (p : P2), isZero p = true → ∀ n l, eval p n l = 0
  | [], _, n, l => rfl
  | c :: cs, h, n, l => by
      simp only [isZero, List.all_cons, Bool.and_eq_true] at h
      simp [P1.eval_of_isZero c h.1 n, eval_of_isZero cs (by simpa [isZero] using h.2) n l]

end P2

end P09.PolyCert
