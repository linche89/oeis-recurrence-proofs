import Mathlib

/-!
# A215570: definitions

`a n` is the number of arrangements of `n` copies each of `1,2,3,4,5`
(words of length `5n`) such that every prefix of length `j` has sum `≤ 3j`
(the average of the length-`j` prefix sum over all arrangements).
A word is encoded as `w : Fin (5n) → Fin 5`, letter `i` being `(w i).val + 1`.
-/

namespace P08

open Finset

/-- The ballot condition of OEIS A215570 for an encoded word `w`. -/
def IsBallot (n : ℕ) (w : Fin (5 * n) → Fin 5) : Prop :=
  (∀ v : Fin 5, (univ.filter (fun i => w i = v)).card = n) ∧
  ∀ j : Fin (5 * n + 1),
    (∑ i ∈ univ.filter (fun i : Fin (5 * n) => i.val < j.val), ((w i).val + 1)) ≤ 3 * j.val

instance (n : ℕ) : DecidablePred (IsBallot n) := by
  intro w; unfold IsBallot; infer_instance

/-- **A215570**, directly from the definition. -/
def a (n : ℕ) : ℕ := (univ.filter (IsBallot n)).card

/-! ## A dynamic program (used only for numerical cross-checks)

State = vector of counts already used; the prefix condition depends only on
the counts (`2·Σ v c_v ≤ (k+1)·Σ c_v`).  One table on `[0,N]^k` gives all
`a(0..N)` at once.  `dpValues 5 N` is *not* proved equal to `a`; it agrees with
`a` for `n ≤ 1` (checked from the definition) and with the OEIS b-file. -/
def dpValues (k N : ℕ) : List ℕ := Id.run do
  let D := N + 1
  let size := D ^ k
  let mut arr : Array ℕ := Array.mkEmpty size
  for idx in [0:size] do
    let mut x := idx
    let mut S := 0
    let mut L := 0
    let mut val := 0
    let mut stride := 1
    for v in [0:k] do
      let c := x % D
      x := x / D
      S := S + (v + 1) * c
      L := L + c
      if c > 0 then val := val + arr[idx - stride]!
      stride := stride * D
    if L = 0 then val := 1
    else if (k + 1) * L < 2 * S then val := 0
    arr := arr.push val
  return (List.range (N + 1)).map (fun n => arr[n * ((D ^ k - 1) / N)]!)

/-! ## The closed form (paper, Theorem 2 / formula (7)) -/

/-- Generalised binomial coefficient `x(x-1)…(x-k+1)/k!` for `x : ℚ`. -/
def gbin (x : ℚ) (k : ℕ) : ℚ := (∏ i ∈ range k, (x - i)) / (k.factorial : ℚ)

/-- The summand `T_α(n,j)` of (7). -/
def T (α : ℚ) (n j : ℕ) : ℚ :=
  2 ^ (n + 1) * (-1) ^ j * (n.factorial : ℚ) * ((n + 1).factorial : ℚ) ^ 2 *
      ((2 * n - 2 * j).factorial : ℚ) /
    (((3 * n + 1).factorial : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) *
      ((n - 2 * j).factorial : ℚ)) *
    gbin (2 * (n : ℚ) + α - j) (n + 1)

/-- `σ_α(n) = Σ_{j=0}^{⌊n/2⌋} T_α(n,j)`. -/
def sigma (α : ℚ) (n : ℕ) : ℚ := ∑ j ∈ range (n / 2 + 1), T α n j

/-- The normalised sequence `u_n = σ_{1/2}(n) - σ_0(n)`. -/
def u (n : ℕ) : ℚ := sigma (1 / 2) n - sigma 0 n

/-- The normalising factor `(5n)! / (n!^3 (n+1)!^2)`. -/
def F (n : ℕ) : ℚ :=
  ((5 * n).factorial : ℚ) / ((n.factorial : ℚ) ^ 3 * ((n + 1).factorial : ℚ) ^ 2)

/-- Closed form for `a(n)`: `F(n) · u_n`. -/
def closedA (n : ℕ) : ℚ := F n * u n

/-! ## The recurrence -/

/-- Normalised operator coefficients `p_0..p_3` (KK23, Conjecture 15). -/
def p (k : ℕ) (n : ℚ) : ℚ :=
  match k with
  | 0 => -2 * (n + 1) * (n + 2) * (65 * n ^ 3 + 593 * n ^ 2 + 1772 * n + 1740)
  | 1 => 2015 * n ^ 5 + 24428 * n ^ 4 + 114387 * n ^ 3 + 258294 * n ^ 2 + 281088 * n + 118368
  | 2 => -4 * (910 * n ^ 5 + 11032 * n ^ 4 + 52047 * n ^ 3 + 119686 * n ^ 2 + 134365 * n + 58980)
  | 3 => 3 * (3 * n + 8) * (3 * n + 10) * (65 * n ^ 3 + 398 * n ^ 2 + 781 * n + 496)
  | _ => 0

/-- Coefficients `c_0..c_3` of the conjectured order-3, degree-15 recurrence (OEIS A215570). -/
def c (k : ℕ) (n : ℚ) : ℚ :=
  match k with
  | 0 => -250 * (5 * n + 1) * (5 * n + 2) * (5 * n + 3) * (5 * n + 4) * (5 * n + 6) * (5 * n + 7) *
      (5 * n + 8) * (5 * n + 9) * (5 * n + 11) * (5 * n + 12) * (5 * n + 13) * (5 * n + 14) *
      (65 * n ^ 3 + 593 * n ^ 2 + 1772 * n + 1740)
  | 1 => 25 * (n + 1) * (n + 2) * (5 * n + 6) * (5 * n + 7) * (5 * n + 8) * (5 * n + 9) *
      (5 * n + 11) * (5 * n + 12) * (5 * n + 13) * (5 * n + 14) *
      (2015 * n ^ 5 + 24428 * n ^ 4 + 114387 * n ^ 3 + 258294 * n ^ 2 + 281088 * n + 118368)
  | 2 => -20 * (n + 1) * (n + 2) ^ 3 * (5 * n + 11) * (5 * n + 12) * (5 * n + 13) * (5 * n + 14) *
      (910 * n ^ 5 + 11032 * n ^ 4 + 52047 * n ^ 3 + 119686 * n ^ 2 + 134365 * n + 58980) *
      (n + 3) ^ 2
  | 3 => 3 * (n + 1) * (n + 2) ^ 3 * (n + 4) ^ 2 * (3 * n + 8) * (3 * n + 10) *
      (65 * n ^ 3 + 398 * n ^ 2 + 781 * n + 496) * (n + 3) ^ 4
  | _ => 0

/-- Apply the raw operator `Σ_{k=0}^{3} c_k(n) S^k` to a sequence. -/
def rawRec (f : ℕ → ℚ) (n : ℕ) : ℚ := ∑ k ∈ range 4, c k n * f (n + k)

/-- Apply the normalised operator `Σ_{k=0}^{3} p_k(n) S^k` to a sequence. -/
def normRec (f : ℕ → ℚ) (n : ℕ) : ℚ := ∑ k ∈ range 4, p k n * f (n + k)

end P08
