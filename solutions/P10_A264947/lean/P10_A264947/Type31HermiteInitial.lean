import P10_A264947.Type31HermiteRows

namespace P10_A264947.Type31.Hermite
open Grid Type211.Hermite

def rawNum : Expr :=
  let d := coef 1
  let h := coef 6
  let x := Type31.x
  let A := d 1+2*d 2*x+3*d 3*x^2
  24*(d 4)^2*(h 0+h 1*x+h 2*x^2) - 6*d 4*h 3*A -
    h 4*d 4*(8*d 0+12*d 1*x+16*d 2*x^2) + 5*h 4*d 3*A
def rawDen : Expr := 24*(coef 1 4)^2*ampDen

private def residual : Expr :=
  let f := reducedForm 0
  let b := binit
  let W := model.scale 0
  let G := model.pole
  rawNum*f.den*b.den*W*G^3-rawDen*(b.den*W*f.pack*G^2+f.den*model.transverseNum b)

private theorem initial_check : residual.tidy.normZero=true := by native_decide

private theorem raw_value {R : Type*} [Field R] [CharZero R] (x H : R) (d h : ℕ → R)
    (hd : d 4≠0) (hH : H≠0) :
    let A := d 1+2*d 2*x+3*d 3*x^2
    (24*(d 4)^2*(h 0+h 1*x+h 2*x^2)-6*d 4*h 3*A-
      h 4*d 4*(8*d 0+12*d 1*x+16*d 2*x^2)+5*h 4*d 3*A)/(24*(d 4)^2*H) =
    Type211.reduced x (fun i => d i/16) (fun i => h i/H) := by
  let D := fun j => d j/16
  let A := D 1+2*D 2*x+3*D 3*x^2
  let R3 := -A/(4*D 4)
  change _ = h 0/H+h 1/H*x+h 2/H*x^2+h 3/H*R3+
    h 4/H*(-(D 0+3/2*D 1*x+2*D 2*x^2+5/2*D 3*R3)/(3*D 4))
  dsimp only [R3,A,D]
  field_simp [hd,hH]
  ring

theorem initial_reduction {R : Type*} [Field R] [CharZero R] (v : Axis → R)
    (hf : (reducedForm 0).den.eval v≠0) (hb : binit.den.eval v≠0)
    (hw : (model.scale 0).eval v≠0) (hg : model.pole.eval v≠0)
    (h4 : (coef 1 4).eval v≠0) (hH : ampDen.eval v≠0) :
    Type211.reduced (v .X) (discCoeff v) (ampCoeff v) =
      model.value (reducedForm 0) v + model.transverse binit v := by
  have h := raw_value (v .X) (ampDen.eval v) (fun i => (coef 1 i).eval v)
    (fun i => (coef 6 i).eval v) h4 hH
  have hraw : rawNum.eval v/rawDen.eval v = Type211.reduced (v .X) (discCoeff v) (ampCoeff v) := by
    change _ = Type211.reduced (v .X) (fun i => (coef 1 i).eval v/16)
      (fun i => (coef 6 i).eval v/ampDen.eval v)
    rw [← h]
    simp only [rawNum,rawDen,eval_add,eval_mul,eval_sub,eval_pow,Type31.x,Expr.eval]
    norm_num
  rw [← hraw]
  have hD : rawDen.eval v≠0 := by
    change ((24:ℤ):R)*(coef 1 4).eval v^2*ampDen.eval v≠0
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h4)) hH
  have he := Elliptic.Connection.checked_zero _ initial_check v
  change rawNum.eval v*(reducedForm 0).den.eval v*binit.den.eval v*(model.scale 0).eval v*model.pole.eval v^3 +
    -(rawDen.eval v*(binit.den.eval v*(model.scale 0).eval v*(reducedForm 0).pack.eval v*model.pole.eval v^2+
    (reducedForm 0).den.eval v*(model.transverseNum binit).eval v)) = 0 at he
  change _ = (reducedForm 0).pack.eval v/((reducedForm 0).den.eval v*model.pole.eval v^1) +
    (model.transverseNum binit).eval v/(binit.den.eval v*(model.scale 0).eval v*model.pole.eval v^3)
  field_simp [hD,hf,hb,hw,hg]
  linear_combination he

end P10_A264947.Type31.Hermite
