import P09_A215562.Binomial

namespace P09
open Finset

/-- The positive triple sum (8), for `n ≥ 1`. -/
def posA (n : ℕ) : ℚ :=
  ∑ s ∈ range (n / 3 + 1), ∑ t ∈ range (n / 2 + 1),
    if 3 * s + 2 * t ≤ n then
      ((n - s - t - 1).factorial : ℚ) /
        ((s.factorial : ℚ) ^ 2 * (t.factorial : ℚ) * ((n - 3 * s - 2 * t).factorial : ℚ)) *
      ∑ l ∈ range (n - s - t), Bnl n l *
        ∑ i ∈ range (n - s - t - l),
          (((n - 3 * s - 2 * t).choose i : ℚ) * 2 ^ i * negBin (2 * n - t) (n - s - t - 1 - l - i))
    else 0

end P09
