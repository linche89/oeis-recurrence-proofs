/-
# The certificate layer: computable checks on the supplied integer data

Everything here is computable. The data are parsed from the string literals in `Data.lean`,
which `code/lean_gen/gen_data.py` generates from `certificates/`. The checks are
evaluated with `native_decide`; see `AUDIT.md`.

* `ore4_ok`   : the type-4 Ore left-multiple identity
                S^19 · Q = Σ_{j=0}^{18} N_j S^j θ^j L_θ  in ℤ[t]⟨θ⟩, with θ t = t θ + t.
* `mellin4_ok`: the Mellin conversion of the θ-operator Q to the supplied order-5 recurrence,
                r_ℓ(n) = (1/g) Σ_k q_{k,5-ℓ} (n+ℓ)^k.
* `lead_ok`   : for all four nontrivial component recurrences, every coefficient of
                c_{r}(n+1) has the same strict sign, so c_r(n) ≠ 0 for every n ≥ 1.
* `rankModP`  : rank modulo 65521 of the exclusion matrices M[n,(j,k)] = n^k a(n+j),
                computed by Gaussian elimination.
-/
import P10_A264947.Data
import P10_A264947.ModularRankData

namespace P10_A264947.Checks
open P10_A264947.Data

/-! ### Parsing -/

def parseRows (s : String) : List (List Int) :=
  (s.splitOn ";").map fun r => ((r.splitOn ",").filter (· ≠ "")).map fun x => x.toInt!

def rec4 : List (List Int) := parseRows rec4Str
def rec22 : List (List Int) := parseRows rec22Str
def rec31 : List (List Int) := parseRows rec31Str
def rec211 : List (List Int) := parseRows rec211Str
/-- The geometric component: `b(n+1) + 3 b(n) = 0`. -/
def rec1111 : List (List Int) := [[3], [1]]

/-! ### Dense integer polynomials (ascending coefficient lists) -/

def padd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def pscale (c : Int) (p : List Int) : List Int := p.map (c * ·)

def pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

def psub (p q : List Int) : List Int := padd p (pscale (-1) q)

def pIsZero (p : List Int) : Bool := p.all (· == 0)

def ppow (p : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => pmul (ppow p k) p

/-- `θ = t d/dt` on a polynomial in `t`. -/
def ptheta (p : List Int) : List Int := p.mapIdx fun i c => (i : Int) * c

/-- Taylor shift `p(n) ↦ p(n+1)`. -/
def pshift1 (p : List Int) : List Int :=
  (p.mapIdx fun k c => pscale c (ppow [1, 1] k)).foldr padd []

/-! ### Type-4 Ore identity -/

/-- `θ · A` for an operator `A = Σ_k a_k(t) θ^k`, using `θ a = a θ + t a'`. -/
def thetaMul (A : List (List Int)) : List (List Int) :=
  (List.range (A.length + 1)).map fun k =>
    padd (ptheta (A.getD k [])) (if k = 0 then [] else A.getD (k - 1) [])

def ore4_check : Bool :=
  let L := parseRows ore4BaseStr
  let Q := parseRows ore4QStr
  let S := (parseRows ore4SStr).headD []
  let N := parseRows ore4NStr
  let m := ore4m
  -- A_j = θ^j L
  let As := (List.range (m + 1)).foldl (fun acc _ => acc ++ [thetaMul (acc.getLastD [])]) [L]
  let Bs := (List.range (m + 1)).map fun j => pmul (N.getD j []) (ppow S j)
  let Sm1 := ppow S (m + 1)
  N.length == m + 1 &&
  (List.range (max Q.length ((As.getLastD []).length))).all fun k =>
    let lhs := pmul Sm1 (Q.getD k [])
    let rhs := (List.range (m + 1)).foldl
      (fun acc j => padd acc (pmul (Bs.getD j []) ((As.getD j []).getD k []))) []
    pIsZero (psub lhs rhs)

/-! ### Type-4 Mellin conversion -/

def listGcd (l : List Int) : Nat := l.foldl (fun g x => Nat.gcd g x.natAbs) 0

def mellin4_check : Bool :=
  let Q := parseRows ore4QStr   -- Q.getD k [] = t-coefficients of q_k
  let dd := 5
  let computed : List (List Int) := (List.range (dd + 1)).map fun ell =>
    (List.range Q.length).foldl (fun acc k =>
      padd acc (pscale ((Q.getD k []).getD (dd - ell) 0) (ppow [(ell : Int), 1] k))) []
  let g : Int := listGcd computed.flatten
  let trim : List Int → List Int := fun p => (p.reverse.dropWhile (· == 0)).reverse
  g != 0 && rec4.length == dd + 1 &&
  (List.range (dd + 1)).all fun ell =>
    pIsZero (psub (computed.getD ell []) (pscale g (rec4.getD ell []))) &&
    (trim (computed.getD ell [])).length == (trim (rec4.getD ell [])).length

/-! ### Leading coefficients have no zero at positive integers -/

def uniformSign (p : List Int) : Bool := p ≠ [] && (p.all (· > 0) || p.all (· < 0))

/-- Every coefficient of `c_r(n+1)` has the same strict sign. -/
def leadPositive (rows : List (List Int)) : Bool := uniformSign (pshift1 (rows.getLastD []))

def orders_ok : Bool :=
  rec4.length == 6 && rec22.length == 13 && rec31.length == 254 && rec211.length == 146

def maxDeg (rows : List (List Int)) : Nat :=
  rows.foldl (fun m r => max m (r.length - 1)) 0

def degrees_ok : Bool :=
  maxDeg rec4 == 24 && maxDeg rec22 == 54 && maxDeg rec31 == 16 && maxDeg rec211 == 9

/-! ### Exclusion minors modulo 65521 -/

def terms65521 : Array Nat := ((parseRows terms65521Str).headD []).toArray.map Int.toNat

def powMod (b e p : Nat) : Nat := Id.run do
  let mut r := 1 % p
  let mut x := b % p
  let mut k := e
  while k > 0 do
    if k % 2 == 1 then r := r * x % p
    x := x * x % p
    k := k / 2
  return r

/-- The `(r+1)(d+1)`-square matrix `M[i,(j,k)] = n^k a(n+j) mod p`, `n = i+1`, flattened
row-major with column index `j*(d+1)+k`. -/
def lbMatrix (p r d : Nat) (t : Array Nat) : Array Nat := Id.run do
  let N := (r + 1) * (d + 1)
  let mut M := Array.replicate (N * N) 0
  for i in [0:N] do
    let n := i + 1
    for j in [0:r+1] do
      for k in [0:d+1] do
        M := M.set! (i * N + j * (d + 1) + k) (powMod n k p * (t[n + j]! % p) % p)
  return M

/-- Rank modulo `p` (prime) by forward Gaussian elimination. -/
def rankModP (p N : Nat) (M0 : Array Nat) : Nat := Id.run do
  let mut M := M0
  let mut rank := 0
  for col in [0:N] do
    let mut piv := N
    for i in [rank:N] do
      if piv == N && M[i * N + col]! % p != 0 then piv := i
    if piv < N then
      if piv != rank then
        for k in [col:N] do
          let x := M[rank * N + k]!
          let y := M[piv * N + k]!
          M := M.set! (rank * N + k) y
          M := M.set! (piv * N + k) x
      let inv := powMod M[rank * N + col]! (p - 2) p
      for i in [rank + 1:N] do
        let c := M[i * N + col]! % p
        if c != 0 then
          let f := c * inv % p
          for k in [col:N] do
            M := M.set! (i * N + k) ((M[i * N + k]! + p - f * M[rank * N + k]! % p) % p)
      rank := rank + 1
  return rank

/-- The original sample matrix, with columns ordered first by recurrence
shift and then by polynomial degree. -/
def minorTable (r d : Nat) : ModularRank.Table ((r+1)*(d+1)) :=
  Vector.ofFn fun i => Vector.ofFn fun c =>
    let n := i.val+1
    let j := c.val/(d+1)
    let k := c.val%(d+1)
    ((n^k % 65521) * terms65521[n+j]!) % 65521

/-- Executable rank of the actual sample table modulo 65521. -/
def minorRank (r d : Nat) : Nat :=
  ModularRank.rank 65521 ((r+1)*(d+1)) (minorTable r d)

end P10_A264947.Checks
