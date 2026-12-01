import P09_A215562.Defs

namespace P09
open Finset

/-- Multinomial weight for r=n−3s−2t single steps, t double steps and s marked pairs. -/
def rFactor (n s t : ℕ) : ℚ :=
  ((n-s-t-1).factorial : ℚ) /
    ((s.factorial : ℚ)^2 * (t.factorial : ℚ) * ((n-3*s-2*t).factorial : ℚ))

/-- The row polynomial R_n(v) of the single-sum reduction, evaluated in a rational algebra. -/
def rowR {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (v : R) : R :=
  ∑ s ∈ range (n/3+1), ∑ t ∈ range (n/2+1), if 3*s+2*t ≤ n then
    algebraMap ℚ R (rFactor n s t) * v^(s+t) * (1+2*v)^(n-3*s-2*t) * (1-v)^t else 0

/-- Constant term of (1+2v+w)^a (v(1−v)+v/w)^b. -/
def balancedWeight {R : Type*} [CommRing R] (v : R) (a b : ℕ) : R :=
  ∑ s ∈ range (a+1), (a.choose s : R)*(b.choose s : R)*
    (1+2*v)^(a-s)*(v*(1-v))^(b-s)*v^s

/-- Number of circular arrangements of k double steps and n−2k single steps with marked origin. -/
def luc (n k : ℕ) : ℕ :=
  (n-k).choose k + if k=0 then 0 else (n-k-1).choose (k-1)

/-- The binomial-square polynomial from the Legendre generating function. -/
def rowJ {R : Type*} [CommRing R] (n : ℕ) (v : R) : R :=
  ∑ j ∈ range (n+1), (n.choose j : R)^2 * v^j

end P09
