import P08_A215570.Defs

namespace P08
open Finset

/-- `a(n) = C(5n,n) · (4n)!/(n!(3n+1)!) · [x^n] (1+x)^{3n+1} (1-x)^{-2n} Σ_j C(n,j)^2 x^j`,
with `[x^m](1-x)^{-2n} = C(2n+m-1, m)` (valid also for `n = 0` with truncated subtraction). -/
def posA (n : ℕ) : ℚ :=
  ((5 * n).choose n : ℚ) * ((4 * n).factorial : ℚ) / ((n.factorial : ℚ) * ((3 * n + 1).factorial : ℚ)) *
    ∑ j ∈ range (n + 1), ((n.choose j : ℚ) ^ 2 *
      ∑ i ∈ range (n - j + 1),
        (((3 * n + 1).choose i : ℚ) * ((2 * n + (n - j - i) - 1).choose (n - j - i) : ℚ)))

end P08
