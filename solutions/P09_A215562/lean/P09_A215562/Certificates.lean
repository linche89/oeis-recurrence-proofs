import P09_A215562.Data
import Mathlib.Tactic.Linarith

/-!
# Machine-checked certificate layer for A215562

Every identity is first verified as a finite computation on coefficient
lists (`native_decide`), then transported to an identity of rational
numbers valid for **all** `n l : ℚ` by the evaluation lemmas of
`P09_A215562.PolyCert`.  No sampling is involved: the computation shows
that a certain polynomial expression has all coefficients equal to zero.
-/

set_option maxHeartbeats 0

namespace P09
open PolyCert

/-- `p - q` on bivariate polynomials. -/
def sub2 (p q : P2) : P2 := P2.add p (P2.neg q)
/-- `p - q` on univariate polynomials. -/
def sub1 (p q : P1) : P1 := P1.add p (P1.neg q)

theorem eval_sub2 (p q : P2) (n l : ℚ) : (sub2 p q).eval n l = p.eval n l - q.eval n l := by
  simp [sub2, P2.eval_add, P2.eval_neg]; ring

theorem eval_sub1 (p q : P1) (x : ℚ) : (sub1 p q).eval x = p.eval x - q.eval x := by
  simp [sub1, P1.eval_add, P1.eval_neg]; ring

/-- A univariate polynomial viewed as a bivariate one (constant in `l`). -/
def lift (p : P1) : P2 := [p]

@[simp] theorem eval_lift (p : P1) (n l : ℚ) : (lift p).eval n l = p.eval n := by
  simp [lift]

/-! ### Component `zero` (alpha = 0, order 3) -/

namespace Zero

/-- Cleared form of (20): `D · Σ_j p_j cNum_j cMul_j = N · G`. -/
def e20 : P2 :=
  sub2 (P2.mul D (List.foldr P2.add []
    [P2.mul (lift op0) (P2.mul cNum0 cMul0), P2.mul (lift op1) (P2.mul cNum1 cMul1),
     P2.mul (lift op2) (P2.mul cNum2 cMul2), P2.mul (lift op3) (P2.mul cNum3 cMul3)]))
    (P2.mul N G)

/-- `G = cDen_j · cMul_j` for each `j`, so `cMul_j = G / cDen_j`. -/
def e20den : List P2 :=
  [sub2 (P2.mul cDen0 cMul0) G, sub2 (P2.mul cDen1 cMul1) G,
   sub2 (P2.mul cDen2 cMul2) G, sub2 (P2.mul cDen3 cMul3) G]

/-- Cleared form of (21): `rhoNum · D(l) · B(l+1) = rhoDen · D(l+1) · A(l)`. -/
def e21 : P2 :=
  sub2 (P2.mul rhoNum (P2.mul D (P2.shiftL B 1))) (P2.mul rhoDen (P2.mul (P2.shiftL D 1) A))

/-- (22): `A(l) X(l+1) - B(l) X(l) = N(l)`. -/
def e22 : P2 := sub2 (sub2 (P2.mul A (P2.shiftL X 1)) (P2.mul B X)) N

theorem e20_check : P2.isZero e20 = true := by native_decide
theorem e20den_check : e20den.all P2.isZero = true := by native_decide
theorem e21_check : P2.isZero e21 = true := by native_decide
theorem e22_check : P2.isZero e22 = true := by native_decide

end Zero

/-! ### Component `half` (alpha = 1/2, order 4) -/

namespace Half

/-- Cleared form of (20) for the half component. -/
def e20 : P2 :=
  sub2 (P2.mul D (List.foldr P2.add []
    [P2.mul (lift op0) (P2.mul cNum0 cMul0), P2.mul (lift op1) (P2.mul cNum1 cMul1),
     P2.mul (lift op2) (P2.mul cNum2 cMul2), P2.mul (lift op3) (P2.mul cNum3 cMul3),
     P2.mul (lift op4) (P2.mul cNum4 cMul4)]))
    (P2.mul N G)

/-- `G = cDen_j · cMul_j` for each `j`. -/
def e20den : List P2 :=
  [sub2 (P2.mul cDen0 cMul0) G, sub2 (P2.mul cDen1 cMul1) G, sub2 (P2.mul cDen2 cMul2) G,
   sub2 (P2.mul cDen3 cMul3) G, sub2 (P2.mul cDen4 cMul4) G]

/-- Cleared form of (21) for the half component. -/
def e21 : P2 :=
  sub2 (P2.mul rhoNum (P2.mul D (P2.shiftL B 1))) (P2.mul rhoDen (P2.mul (P2.shiftL D 1) A))

/-- (22) for the half component. -/
def e22 : P2 := sub2 (sub2 (P2.mul A (P2.shiftL X 1)) (P2.mul B X)) N

theorem e20_check : P2.isZero e20 = true := by native_decide
theorem e20den_check : e20den.all P2.isZero = true := by native_decide
theorem e21_check : P2.isZero e21 = true := by native_decide
theorem e22_check : P2.isZero e22 = true := by native_decide

end Half

/-! ### Transport to identities over `ℚ` -/

/-- Gosper identity (22) for the zero component, for all `n l : ℚ`. -/
theorem zero_gosper (n l : ℚ) :
    Zero.A.eval n l * Zero.X.eval n (l + 1) - Zero.B.eval n l * Zero.X.eval n l
      = Zero.N.eval n l := by
  have h := P2.eval_of_isZero _ Zero.e22_check n l
  simp only [Zero.e22, eval_sub2, P2.eval_mul, P2.eval_shiftL] at h
  linarith

/-- Gosper identity (22) for the half component, for all `n l : ℚ`. -/
theorem half_gosper (n l : ℚ) :
    Half.A.eval n l * Half.X.eval n (l + 1) - Half.B.eval n l * Half.X.eval n l
      = Half.N.eval n l := by
  have h := P2.eval_of_isZero _ Half.e22_check n l
  simp only [Half.e22, eval_sub2, P2.eval_mul, P2.eval_shiftL] at h
  linarith

/-- Ratio identity (21), zero component, for all `n l : ℚ`. -/
theorem zero_ratio (n l : ℚ) :
    Zero.rhoNum.eval n l * (Zero.D.eval n l * Zero.B.eval n (l + 1))
      = Zero.rhoDen.eval n l * (Zero.D.eval n (l + 1) * Zero.A.eval n l) := by
  have h := P2.eval_of_isZero _ Zero.e21_check n l
  simp only [Zero.e21, eval_sub2, P2.eval_mul, P2.eval_shiftL] at h
  linarith

/-- Ratio identity (21), half component, for all `n l : ℚ`. -/
theorem half_ratio (n l : ℚ) :
    Half.rhoNum.eval n l * (Half.D.eval n l * Half.B.eval n (l + 1))
      = Half.rhoDen.eval n l * (Half.D.eval n (l + 1) * Half.A.eval n l) := by
  have h := P2.eval_of_isZero _ Half.e21_check n l
  simp only [Half.e21, eval_sub2, P2.eval_mul, P2.eval_shiftL] at h
  linarith

/-- Cleared identity (20), zero component:
`D · Σ_j p_j(n) · cNum_j · (G / cDen_j) = N · G`, for all `n l : ℚ`. -/
theorem zero_shift (n l : ℚ) :
    Zero.D.eval n l *
      (Zero.op0.eval n * (Zero.cNum0.eval n l * Zero.cMul0.eval n l) +
       (Zero.op1.eval n * (Zero.cNum1.eval n l * Zero.cMul1.eval n l) +
       (Zero.op2.eval n * (Zero.cNum2.eval n l * Zero.cMul2.eval n l) +
       (Zero.op3.eval n * (Zero.cNum3.eval n l * Zero.cMul3.eval n l) + 0))))
      = Zero.N.eval n l * Zero.G.eval n l := by
  have h := P2.eval_of_isZero _ Zero.e20_check n l
  simp only [Zero.e20, eval_sub2, P2.eval_mul, List.foldr_cons, List.foldr_nil, P2.eval_add,
    eval_lift, P2.eval_nil] at h
  linarith

/-- Cleared identity (20), half component, for all `n l : ℚ`. -/
theorem half_shift (n l : ℚ) :
    Half.D.eval n l *
      (Half.op0.eval n * (Half.cNum0.eval n l * Half.cMul0.eval n l) +
       (Half.op1.eval n * (Half.cNum1.eval n l * Half.cMul1.eval n l) +
       (Half.op2.eval n * (Half.cNum2.eval n l * Half.cMul2.eval n l) +
       (Half.op3.eval n * (Half.cNum3.eval n l * Half.cMul3.eval n l) +
       (Half.op4.eval n * (Half.cNum4.eval n l * Half.cMul4.eval n l) + 0)))))
      = Half.N.eval n l * Half.G.eval n l := by
  have h := P2.eval_of_isZero _ Half.e20_check n l
  simp only [Half.e20, eval_sub2, P2.eval_mul, List.foldr_cons, List.foldr_nil, P2.eval_add,
    eval_lift, P2.eval_nil] at h
  linarith

/-! ### Ore common multiple: `A_* P = B_* Q = C · L` coefficientwise -/

namespace Ore

/-- Zero-component operator coefficients `P_0..P_3`. -/
def Pz : List P1 := [Zero.op0, Zero.op1, Zero.op2, Zero.op3]
/-- Half-component operator coefficients `Q_0..Q_4`. -/
def Qh : List P1 := [Half.op0, Half.op1, Half.op2, Half.op3, Half.op4]
/-- Left multipliers `A_0..A_4`. -/
def Az : List P1 := [Az0, Az1, Az2, Az3, Az4]
/-- Left multipliers `B_0..B_3`. -/
def Bh : List P1 := [Bh0, Bh1, Bh2, Bh3]
/-- Coefficients `L_0..L_7` of the order-seven operator. -/
def Lc : List P1 := [L0, L1, L2, L3, L4, L5, L6, L7]

/-- Coefficient of `S^k` in the Ore product `(Σ_i X_i S^i)(Σ_j Y_j S^j)`:
`Σ_{i+j=k} X_i(n) Y_j(n+i)`. -/
def oreCoeff (X Y : List P1) (k : ℕ) : P1 :=
  ((List.range (k + 1)).map (fun i =>
    P1.mul (X.getD i []) (P1.comp (Y.getD (k - i) []) (i : ℚ)))).foldr P1.add []

/-- All eight coefficient identities of `A_* P = C L` and `B_* Q = C L`. -/
def checkAll : Bool :=
  (List.range 8).all (fun k =>
    P1.isZero (sub1 (oreCoeff Az Pz k) (P1.mul Cd (Lc.getD k []))) &&
    P1.isZero (sub1 (oreCoeff Bh Qh k) (P1.mul Cd (Lc.getD k []))))

theorem checkAll_true : checkAll = true := by native_decide

/-- Every coefficient of `C(n)` is positive, hence `C(n) > 0` for `n ≥ 0`. -/
theorem Cd_coeffs_pos : Cd.all (fun c => decide (0 < c)) = true := by native_decide

end Ore

/-! ### Conversion between the normalised operator `L` and the raw operator `r` -/

namespace Raw

/-- `Π_{t=1}^{m} (c·n + t)` as a polynomial in `n`. -/
def prodLin (c : ℚ) (m : ℕ) : P1 :=
  ((List.range m).map (fun t : ℕ => ([(t : ℚ) + 1, c] : P1))).foldr P1.mul [1]

/-- Raw coefficients `r_0..r_7`. -/
def rc : List P1 := [r0, r1, r2, r3, r4, r5, r6, r7]

/-- `r_j(n) · Π_{t≤4j}(4n+t) · Mden(n) = Mnum(n) · L_j(n) · (Π_{t≤j}(n+t))^4` for `j = 0..7`. -/
def convCheck : Bool :=
  (List.range 8).all (fun j =>
    P1.isZero (sub1 (P1.mul (rc.getD j []) (P1.mul (prodLin 4 (4 * j)) Mden))
      (P1.mul Mnum (P1.mul (Ore.Lc.getD j [])
        (P1.mul (prodLin 1 j) (P1.mul (prodLin 1 j) (P1.mul (prodLin 1 j) (prodLin 1 j))))))))

theorem convCheck_true : convCheck = true := by native_decide

/-- The leading raw coefficient `r_7` has only positive coefficients. -/
theorem r7_coeffs_pos : r7.all (fun c => decide (0 < c)) = true := by native_decide

end Raw

end P09
