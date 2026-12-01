import Mathlib
import P09_A215562.Certificates

/-!
# A215562: definitions

`a n` is the number of arrangements of `n` copies each of `1,2,3,4`
(words of length `4n`) such that every prefix of length `j` has sum `≤ 5j/2`
(the average of the length-`j` prefix sum over all arrangements), i.e.
`2 · (prefix sum) ≤ 5j`.  A word is encoded as `w : Fin (4n) → Fin 4`,
letter `i` being `(w i).val + 1`.
-/

namespace P09

open Finset PolyCert

/-- The ballot condition of OEIS A215562 for an encoded word `w`. -/
def IsBallot (n : ℕ) (w : Fin (4 * n) → Fin 4) : Prop :=
  (∀ v : Fin 4, (univ.filter (fun i => w i = v)).card = n) ∧
  ∀ j : Fin (4 * n + 1),
    2 * (∑ i ∈ univ.filter (fun i : Fin (4 * n) => i.val < j.val), ((w i).val + 1)) ≤ 5 * j.val

instance (n : ℕ) : DecidablePred (IsBallot n) := by
  intro w; unfold IsBallot; infer_instance

/-- **A215562**, directly from the definition. -/
def a (n : ℕ) : ℕ := (univ.filter (IsBallot n)).card

/-- Count-vector dynamic program (numerical cross-checks only; see `P08` for the same code).
Not proved equal to `a`; agrees with `a` for `n ≤ 2` (checked from the definition). -/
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

/-- Generalised binomial coefficient `x(x-1)…(x-k+1)/k!` for `x : ℚ`. -/
def gbin (x : ℚ) (k : ℕ) : ℚ := (∏ i ∈ range k, (x - i)) / (k.factorial : ℚ)

/-- The common factor of the summands of (16):
`2^{2l+3} C(4n,l) (4n-3-3l)/(2n-1-l)^2 · C(2n-1-l, n-1-l)^2`. -/
def W (n l : ℕ) : ℚ :=
  2 ^ (2 * l + 3) * ((4 * n).choose l : ℚ) * ((4 * n : ℚ) - 3 - 3 * l) / ((2 * n : ℚ) - 1 - l) ^ 2 *
    ((2 * n - 1 - l).choose (n - 1 - l) : ℚ) ^ 2

/-- **The single-sum formula (16)**: for `n ≥ 1`,
`a(n) = Σ_{l=0}^{n-1} W(n,l) · (C(2n+1/2, l+2) - C(2n, l+2))`; `S 0 = 1`. -/
def S (n : ℕ) : ℚ :=
  if n = 0 then 1 else
    ∑ l ∈ range n, W n l * (gbin (2 * n + 1 / 2) (l + 2) - gbin (2 * n) (l + 2))

/-- Components `U_α(n,l) = n!^4/(4n)! · W(n,l) · C(2n+α, l+2)`. -/
def U (α : ℚ) (n l : ℕ) : ℚ :=
  (n.factorial : ℚ) ^ 4 / ((4 * n).factorial : ℚ) * W n l * gbin (2 * n + α) (l + 2)

/-- `s_0(n) = Σ_{l<n} U_0(n,l)`, with `s_0(0) = 0`. -/
def s0 (n : ℕ) : ℚ := if n = 0 then 0 else ∑ l ∈ range n, U 0 n l
/-- `s_{1/2}(n) = Σ_{l<n} U_{1/2}(n,l)`, with `s_{1/2}(0) = 1`. -/
def sh (n : ℕ) : ℚ := if n = 0 then 1 else ∑ l ∈ range n, U (1 / 2) n l

/-- Normalised sequence `u_n = s_{1/2}(n) - s_0(n)`, equal to `n!^4 a(n)/(4n)!`. -/
def u (n : ℕ) : ℚ := sh n - s0 n

/-- Apply the operator `Σ_j cs_j(n) S^j` (coefficients as polynomials) to a sequence. -/
def opApply (cs : List P1) (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ range cs.length, (cs.getD j []).eval (n : ℚ) * f (n + j)

/-- The raw order-7, degree-63 recurrence operator applied to `f`. -/
def rawRec (f : ℕ → ℚ) (n : ℕ) : ℚ := opApply Raw.rc f n

/-- The normalised order-7, degree-57 operator `L` applied to `f`. -/
def normRec (f : ℕ → ℚ) (n : ℕ) : ℚ := opApply Ore.Lc f n

end P09
