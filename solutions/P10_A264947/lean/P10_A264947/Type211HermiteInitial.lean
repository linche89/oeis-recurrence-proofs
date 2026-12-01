import P10_A264947.Type211Hermite

/-! The initial z-Hermite identity in the type-211 archive, starting from the
actual reduced spectral amplitude and the rational primitive binit. -/
namespace P10_A264947.Type211.Hermite
open Grid Connection

private def initialData := formData (type211_forms% "binit f0")
def binit := readForm initialData 0 2
def fzero := readForm initialData 1 1

def rawNum : Expr :=
  let d := chartCoeff
  let A := d 1 + 2*d 2*x + 3*d 3*x^2
  24*(d 4)^2*(d 5+d 6*x+d 7*x^2) - 6*d 4*d 8*A -
    d 9*d 4*(8*d 0+12*d 1*x+16*d 2*x^2) + 5*d 9*d 3*A

def rawDen : Expr := 24*(chartCoeff 4)^2*chartCoeff 10

private def residual : Expr :=
  let G := poleProduct
  let d := fzero.den
  let b := binit.den
  let W := scale 0
  rawNum*d*b*W*G^3 - rawDen*(b*W*fzero.pack*G^2 + d*zNum binit)

private theorem check_initial : residual.tidy.normZero = true := by native_decide

private theorem reduced_scaled {R : Type*} [Field R] [CharZero R] (x : R) (d h : ℕ → R)
    (D : R) (hd : d 4 ≠ 0) (hD : D≠0) :
    let A := d 1+2*d 2*x+3*d 3*x^2
    (24*(d 4)^2*(h 0+h 1*x+h 2*x^2) - 6*d 4*h 3*A -
      h 4*d 4*(8*d 0+12*d 1*x+16*d 2*x^2) + 5*h 4*d 3*A)/(24*(d 4)^2*D)
      = reduced x d (fun j => h j/D) := by
  let A := d 1+2*d 2*x+3*d 3*x^2
  let R3 := -A/(4*d 4)
  change _ = h 0/D+h 1/D*x+h 2/D*x^2+h 3/D*R3+
    h 4/D*(-(d 0+3/2*d 1*x+2*d 2*x^2+5/2*d 3*R3)/(3*d 4))
  dsimp [R3,A]
  field_simp [hd,hD]
  ring

theorem initial_reduction {R : Type*} [Field R] [CharZero R] (v : Axis → R)
    (hd : fzero.den.eval v ≠ 0) (hb : binit.den.eval v ≠ 0) (hw : (scale 0).eval v ≠ 0)
    (hG : poleProduct.eval v ≠ 0)
    (h4 : discCoeff (-3*v .t) (v .y) 4 ≠ 0) (hH : amplitudeDen (-3*v .t) (v .y) ≠ 0) :
    reduced (v .X) (discCoeff (-3*v .t) (v .y)) (amplitudeCoeff (-3*v .t) (v .y)) =
      fzero.value v + zCovariant v binit := by
  let r := -3*v .t
  let z := v .y
  have hraw : rawNum.eval v / rawDen.eval v =
      reduced (v .X) (discCoeff r z) (amplitudeCoeff r z) := by
    have h := reduced_scaled (v .X) (discCoeff r z) (fun i => chartAt r z (5+i))
      (amplitudeDen r z) h4 hH
    have hfun : (fun i => chartAt r z (5+i)/amplitudeDen r z) = amplitudeCoeff r z := rfl
    rw [hfun] at h
    rw [← h]
    simp only [rawNum,rawDen,eval_add,eval_mul,eval_sub,eval_pow,chartCoeff_eval,
      discCoeff,amplitudeDen,x,Expr.eval,r,z,Nat.reduceAdd,Int.cast_ofNat,Nat.cast_ofNat]
  rw [← hraw]
  have hD : rawDen.eval v ≠ 0 := by
    change ((24:ℤ):R) * (chartCoeff 4).eval v ^ 2 * (chartCoeff 10).eval v ≠ 0
    simp only [chartCoeff_eval, Int.cast_ofNat]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h4)) hH
  have he := Expr.normZero_sound _ check_initial v
  rw [Expr.eval_tidy] at he
  change rawNum.eval v*fzero.den.eval v*binit.den.eval v*(scale 0).eval v*poleProduct.eval v^3 +
    -(rawDen.eval v*(binit.den.eval v*(scale 0).eval v*fzero.pack.eval v*poleProduct.eval v^2 +
      fzero.den.eval v*(zNum binit).eval v)) = 0 at he
  change _ = fzero.pack.eval v / (fzero.den.eval v * poleProduct.eval v ^ 1) +
    (zNum binit).eval v / (binit.den.eval v*(scale 0).eval v*poleProduct.eval v^3)
  field_simp [hD,hd,hb,hw,hG]
  linear_combination he

end P10_A264947.Type211.Hermite
