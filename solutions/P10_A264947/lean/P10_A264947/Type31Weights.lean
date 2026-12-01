import P10_A264947.Type31Chart

namespace P10_A264947.Type31
open Grid Type211.Hermite

variable {R : Type*} [Field R] [CharZero R]

def chartE (r t : R) := 1+r+r^2+3*t
def chartF (r t : R) := -(1+r)*(r+3*t)/2

def b1 (x r t : R) :=
  (x+2*chartE r t+3*chartF r t+4*r*t)/(4-2*chartE r t-2*chartF r t)
def br (x r t : R) :=
  (x*r^2+2*chartE r t*r+3*chartF r t+4*t)/(4*r^3-2*chartE r t*r-2*chartF r t)

theorem spectral_weight (v : Axis → R) : spectralWeight v =
    ((v .y-1)*(v .y-3*v .t+2)*(2*(v .y)^2+v .y-3*v .t)/(2*v .y)) *
      b1 (v .X) (v .y) (v .t)^3 * br (v .X) (v .y) (v .t) := by
  let u := v .y
  let t := v .t
  let x := v .X
  let E := chartE u t
  let F := chartF u t
  have h1 : b1Num.eval v = 2*(x+2*E+3*F+4*u*t) := by
    simp [b1Num,e,doubleF,Type31.x,Type31.t,r,chartE,chartF,x,t,u,E,F,Expr.eval]
    ring
  have h2 : b1Den.eval v = 2*(4-2*E-2*F) := by
    simp [b1Den,e,doubleF,Type31.t,r,chartE,chartF,t,u,E,F,Expr.eval]
    ring
  have h3 : brNum.eval v = 2*(x*u^2+2*E*u+3*F+4*t) := by
    simp [brNum,e,doubleF,Type31.x,Type31.t,r,chartE,chartF,x,t,u,E,F,Expr.eval]
    ring
  have h4 : brDen.eval v = 2*(4*u^3-2*E*u-2*F) := by
    simp [brDen,e,doubleF,Type31.t,r,chartE,chartF,t,u,E,F,Expr.eval]
    ring
  rw [spectralWeight,h1,h2,h3,h4,mul_div_mul_left _ _ (by norm_num : (2:R)≠0),
    mul_div_mul_left _ _ (by norm_num : (2:R)≠0)]
  congr 3
  simp [jacNum,r,Type31.t,Expr.eval]

variable [Algebra ℚ R]
attribute [local simp] Type211.deriv_numeral

theorem chart_jacobian (u t : R) (Dr Dt : Derivation ℚ R R) (urr : Dr u=1) (urt : Dr t=0)
    (utr : Dt u=0) (utt : Dt t=1) (hu : u≠0) (ht : t≠0) :
    4*t*((Dr (chartE u t)-chartE u t/(2*u))*(Dt (chartF u t)-3*chartF u t/(4*t)) -
      (Dt (chartE u t)-chartE u t/(2*t))*(Dr (chartF u t)-3*chartF u t/(4*u))) =
      (u-1)*(u-3*t+2)*(2*u^2+u-3*t)/(2*u) := by
  have h := jacobian u t hu ht
  simp [chartE,chartF,Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_div,
    smul_eq_mul,urr,urt,utr,utt]
  field_simp [hu,ht] at h ⊢
  linear_combination h

end P10_A264947.Type31
