import Lean.Elab.Term
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The first transverse reduction of the archived type-211 amplitude.
In the coordinates of the package, r is the ratio of omitted and doubled
roots, z=u^(-4), D=16r⁶Δ and H=4r³h. On s²=D we reduce H/s modulo ∂X. -/
namespace P10_A264947.Type211

open Lean Elab Term in
elab "type211_chart_data%" : term => do
  let some dir := (System.FilePath.mk (← readThe Lean.Core.Context).fileName).parent
    | throwError "missing source directory"
  let script := dir / ".." / ".." / "code" / "lean_gen" / "read_type211_chart.py"
  let out ← IO.Process.output {cmd := "python", args := #[script.toString]}
  if out.exitCode != 0 then throwError "type-211 chart reader failed: {out.stderr}"
  return mkStrLit out.stdout

abbrev Mono := ℤ × ℕ × ℕ

private def parseTerm (s : String) : Mono :=
  let a := s.splitOn ","
  ((a.getD 0 "").toInt!, (a.getD 1 "").toNat!, (a.getD 2 "").toNat!)

private def chartText : String := type211_chart_data%

private def chart : Array (List Mono) :=
  (((chartText.splitOn "\n").filter (·.trimAscii.toString != "")).map
    fun row => (row.trimAscii.toString.splitOn " ").map parseTerm).toArray

variable {R : Type*} [Field R] [Algebra ℚ R] [CharZero R]

def val (r z : R) (row : List Mono) :=
  (row.map (fun a => (a.1 : R)*z^a.2.1*r^a.2.2)).sum

omit [CharZero R] in
theorem deriv_numeral (D : Derivation ℚ R R) (n : ℕ) [n.AtLeastTwo] : D (ofNat(n) : R) = 0 := by
  simpa only [Nat.cast_ofNat] using D.map_natCast (ofNat(n) : ℕ)

attribute [local simp] deriv_numeral

omit [CharZero R] in
private theorem val_constant (r z : R) (row : List Mono) (Dx : Derivation ℚ R R)
    (hr : Dx r = 0) (hz : Dx z = 0) : Dx (val r z row) = 0 := by
  induction row with
  | nil => simp [val]
  | cons a row ih =>
    change Dx ((a.1 : R)*z^a.2.1*r^a.2.2 + val r z row) = 0
    simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, hr, hz, ih]

def coefficientRow (i : ℕ) : List Mono := chart[i]!

def chartAt (r z : R) (i : ℕ) := val r z (coefficientRow i)

def discCoeff (r z : R) (i : ℕ) := chartAt r z i

def amplitudeDen (r z : R) := chartAt r z 10

def amplitudeCoeff (r z : R) (i : ℕ) := chartAt r z (5+i) / amplitudeDen r z

def quartic (x : R) (c : ℕ → R) := c 0+x*(c 1+x*(c 2+x*(c 3+x*c 4)))

def discriminant (x r z : R) := quartic x (discCoeff r z)

def amplitude (x r z : R) := quartic x (amplitudeCoeff r z)

private theorem leading_data : chart[4]! = [(-432,2,6)] := by native_decide

omit [Algebra ℚ R] [CharZero R] in
theorem leading (r z : R) : discCoeff r z 4 = -432*z^2*r^6 := by
  simp [discCoeff,chartAt,coefficientRow,leading_data,val]

private def red3 (x : R) (d : ℕ → R) :=
  -(d 1+2*d 2*x+3*d 3*x^2)/(4*d 4)

private def red4 (x : R) (d : ℕ → R) :=
  -(d 0+3/2*d 1*x+2*d 2*x^2+5/2*d 3*red3 x d)/(3*d 4)

def reduced (x : R) (d h : ℕ → R) :=
  h 0+h 1*x+h 2*x^2+h 3*red3 x d+h 4*red4 x d

def primitive (x : R) (d h : ℕ → R) :=
  h 3/(2*d 4)+h 4*(x/(3*d 4)-5*d 3/(12*d 4^2))

private def discDerivative (x : R) (d : ℕ → R) :=
  d 1+x*(2*d 2+x*(3*d 3+x*(4*d 4)))

omit [Algebra ℚ R] in
private theorem reduce_quartic (x : R) (d h : ℕ → R) (hd : d 4 ≠ 0) :
    quartic x h = reduced x d h +
      h 4/(3*d 4)*quartic x d + primitive x d h*discDerivative x d/2 := by
  unfold quartic reduced red4 red3 primitive discDerivative
  field_simp [hd]
  ring

omit [CharZero R] in
private theorem deriv_quartic (x : R) (d : ℕ → R) (Dx : Derivation ℚ R R)
    (hx : Dx x=1) (hd : ∀ i, Dx (d i)=0) : Dx (quartic x d) = discDerivative x d := by
  simp [quartic,discDerivative,Derivation.leibniz,smul_eq_mul,hx,hd]
  ring

private theorem deriv_primitive (x : R) (d h : ℕ → R) (Dx : Derivation ℚ R R)
    (hx : Dx x=1) (hd : ∀ i, Dx (d i)=0) (hh : ∀ i, Dx (h i)=0) (h4 : d 4 ≠ 0) :
    Dx (primitive x d h) = h 4/(3*d 4) := by
  simp [primitive,Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,hx,hd,hh]
  field_simp [h4]

/-- Reduction of any quartic numerator against a quartic square root by
the explicit transverse primitive. All coefficient functions are constant in X. -/
theorem quartic_exact (x s : R) (d h : ℕ → R) (Dx : Derivation ℚ R R)
    (hx : Dx x=1) (dc : ∀ i, Dx (d i)=0) (hc : ∀ i, Dx (h i)=0)
    (hd : d 4 ≠ 0) (hs : s^2=quartic x d) (hroot : s≠0) :
    quartic x h/s = reduced x d h/s + Dx (primitive x d h*s) := by
  have eq := reduce_quartic x d h hd
  have ds := congrArg Dx hs
  change Dx (s^2)=Dx (quartic x d) at ds
  rw [deriv_quartic x d Dx hx dc] at ds
  simp only [Derivation.leibniz_pow, smul_eq_mul, Nat.reduceSub, pow_one, two_nsmul] at ds
  change quartic x h/s = reduced x d h/s + Dx (primitive x d h*s)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,deriv_primitive x d h Dx hx dc hc hd]
  apply (div_eq_iff hroot).mpr
  rw [add_mul,div_mul_cancel₀ _ hroot]
  change s^2=quartic x d at hs
  rw [← hs,← ds] at eq
  linear_combination eq

/-- The recorded H, in the Dtilde basis, is the degree-two Hermite
representative plus the X-derivative of the explicit S_X sqrt(D) primitive. -/
theorem amplitude_exact (x r z s : R) (Dx : Derivation ℚ R R)
    (hx : Dx x=1) (hr : Dx r=0) (hz : Dx z=0) (hs : s^2=discriminant x r z)
    (hroot : s ≠ 0) (hrr : r ≠ 0) (hzz : z ≠ 0) :
    amplitude x r z / s = reduced x (discCoeff r z) (amplitudeCoeff r z)/s +
      Dx (primitive x (discCoeff r z) (amplitudeCoeff r z)*s) := by
  let d := discCoeff r z
  let h := amplitudeCoeff r z
  have dc (i : ℕ) : Dx (d i)=0 := val_constant r z _ Dx hr hz
  have hc (i : ℕ) : Dx (h i)=0 := by
    dsimp only [h,amplitudeCoeff,amplitudeDen,chartAt]
    simp [Derivation.leibniz_div,val_constant r z _ Dx hr hz,smul_eq_mul]
  have hd : d 4 ≠ 0 := by
    change discCoeff r z 4 ≠ 0
    rw [leading]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hzz)) (pow_ne_zero _ hrr)
  exact quartic_exact x s d h Dx hx dc hc hd hs hroot

end P10_A264947.Type211
