import P10_A264947.Type211Amplitude
import P10_A264947.PolynomialGrid

/-! Normalization of the archived type-211 weight, including the ratio b₁/bᵣ,
the full Jacobian and the factor r. The grid certificate checks the identity
as a polynomial over the integers before any division on the regular chart. -/
namespace P10_A264947.Type211

open Grid

private def rowExpr : List Mono → Expr
  | [] => .const 0
  | a::ls => .add (.mul (.mul (.const a.1) (.pow (.var .y) a.2.1)) (.pow (.var .t) a.2.2)) (rowExpr ls)

private def scalar (i : ℕ) := rowExpr (coefficientRow i)

private def linearExpr (i : ℕ) : Expr := .add (scalar i) (.mul (.var .X) (scalar (i+1)))

private def quarticExpr (i : ℕ) : Expr :=
  .add (scalar i) (.mul (.var .X) (.add (scalar (i+1)) (.mul (.var .X)
    (.add (scalar (i+2)) (.mul (.var .X) (.add (scalar (i+3)) (.mul (.var .X) (scalar (i+4)))))))))

private def prodExpr (l : List Expr) := l.foldr Expr.mul (.const 1)

private def normalization : Expr :=
  .add (prodExpr [.const 4, .var .y, .pow (.var .t) 2, scalar 12, scalar 17,
      scalar 13, linearExpr 18, quarticExpr 5])
    (.neg (prodExpr [scalar 11, quarticExpr 0, linearExpr 15, scalar 14, scalar 20, scalar 10]))

private theorem normalization_samples :
    ∀ i : Fin (normalization.bound .X+1), ∀ j : Fin (normalization.bound .y+1),
    ∀ k : Fin (normalization.bound .t+1), normalization.eval (coords (i.val:ℤ) j.val k.val) = 0 := by
  native_decide

variable {R : Type*} [Field R]

private theorem row_eval (x r z : R) (row : List Mono) :
    (rowExpr row).eval (coords x z r) = val r z row := by
  induction row with
  | nil => simp [rowExpr,Expr.eval,val]
  | cons a row ih => simp only [rowExpr,Expr.eval,coords,ih,val,List.map_cons,List.sum_cons]

private theorem scalar_eval (x r z : R) (i : ℕ) :
    (scalar i).eval (coords x z r) = chartAt r z i := row_eval _ _ _ _

def modeNumerator (i : ℕ) (x r z : R) := chartAt r z i + x * chartAt r z (i+1)

private theorem linear_eval (i : ℕ) (x r z : R) :
    (linearExpr i).eval (coords x z r) = modeNumerator i x r z := by
  simp only [linearExpr,Expr.eval,scalar_eval,coords,modeNumerator]

private theorem quartic_eval (i : ℕ) (x r z : R) :
    (quarticExpr i).eval (coords x z r) = quartic x (fun j => chartAt r z (i+j)) := by
  simp only [quarticExpr,Expr.eval,scalar_eval,coords,quartic,Nat.add_zero]

variable [CharZero R]

private theorem normalization_cleared (x r z : R) :
    4*z*r^2*chartAt r z 12*chartAt r z 17*chartAt r z 13*modeNumerator 18 x r z*
      quartic x (fun j => chartAt r z (5+j)) =
    chartAt r z 11*discriminant x r z*modeNumerator 15 x r z*chartAt r z 14*chartAt r z 20*amplitudeDen r z := by
  have he := Expr.zero_of_grid normalization normalization_samples x z r
  simp only [normalization,prodExpr,List.foldr_cons,List.foldr_nil,Expr.eval,scalar_eval,
    quartic_eval,linear_eval,coords,Nat.zero_add] at he
  change _ = chartAt r z 11*quartic x (chartAt r z)*_ * _ * _ * chartAt r z 10
  push_cast at he
  linear_combination he

/-- The spectral formula (2) in orbit211_proof.md scaled by 4r³ for
s=4r³√Δ. The X-linear numerators at offsets 15 and 18 respectively belong
to the doubled and omitted root. -/
def normalizedSpectralWeight (x r z : R) :=
  let J := chartAt r z 11 / chartAt r z 12
  let discP := chartAt r z 13 / chartAt r z 14
  let b1 := modeNumerator 15 x r z / chartAt r z 17
  let br := modeNumerator 18 x r z / chartAt r z 20
  let Δ := discriminant x r z / (16*r^6)
  4*r^3 * (r*J*Δ*b1 / (z*discP*br))

/-- The frozen full spectral weight evaluates to the same H used by the
transverse X-reduction on the common regular domain. -/
theorem normalized_spectral_weight (x r z : R) (hr : r≠0) (hz : z≠0)
    (hd : amplitudeDen r z≠0) (hj : chartAt r z 12≠0)
    (hp : chartAt r z 13≠0) (hdp : chartAt r z 14≠0)
    (hb : chartAt r z 17≠0) (hbr : modeNumerator 18 x r z≠0)
    (hdbr : chartAt r z 20≠0) : normalizedSpectralWeight x r z = amplitude x r z := by
  have ha : amplitude x r z = quartic x (fun j => chartAt r z (5+j)) / amplitudeDen r z := by
    unfold amplitude amplitudeCoeff quartic
    field_simp [hd]
  rw [ha]
  let M := modeNumerator 18 x r z
  let den := 4*z*r^2*chartAt r z 12*chartAt r z 17*chartAt r z 13*M
  let num := chartAt r z 11*discriminant x r z*modeNumerator 15 x r z*chartAt r z 14*chartAt r z 20
  have den_ne : den≠0 := by
    dsimp [den,M]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) hz) (pow_ne_zero _ hr)) hj) hb) hp) hbr
  calc
    normalizedSpectralWeight x r z = num/den := by
      dsimp [normalizedSpectralWeight,num,den,M]
      field_simp [hr,hz,hj,hp,hdp,hb,hbr,hdbr]
      ring
    _ = _ := by
      apply (div_eq_div_iff den_ne hd).mpr
      dsimp only [num,den,M]
      linear_combination -(normalization_cleared x r z)

variable [Algebra ℚ R]

/-- On the regular type-211 chart, the full normalized spectral weight reduces
to three elliptic basis terms modulo the displayed X derivative. -/
theorem spectral_amplitude_exact (x r z s : R) (Dx : Derivation ℚ R R)
    (hx : Dx x=1) (hr : Dx r=0) (hz : Dx z=0) (hs : s^2=discriminant x r z)
    (hroot : s≠0) (hrr : r≠0) (hzz : z≠0) (hd : amplitudeDen r z≠0)
    (hj : chartAt r z 12≠0) (hp : chartAt r z 13≠0) (hdp : chartAt r z 14≠0)
    (hb : chartAt r z 17≠0) (hbr : modeNumerator 18 x r z≠0) (hdbr : chartAt r z 20≠0) :
    normalizedSpectralWeight x r z / s =
      reduced x (discCoeff r z) (amplitudeCoeff r z)/s +
      Dx (primitive x (discCoeff r z) (amplitudeCoeff r z)*s) := by
  rw [normalized_spectral_weight x r z hrr hzz hd hj hp hdp hb hbr hdbr]
  exact amplitude_exact x r z s Dx hx hr hz hs hroot hrr hzz

end P10_A264947.Type211
