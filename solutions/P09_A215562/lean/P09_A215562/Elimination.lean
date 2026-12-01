import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace P09.WalkKernel

variable {R : Type*} [CommRing R]

/-- The quartic relation for the product of two quantities with coupled
quadratic equations. Both multipliers are polynomial division quotients. -/
private theorem quartic (x y A B C D : R) (hx : x^2 = A*y+B) (hy : y^2 = C*x+D) :
    (x*y)^4 - 3*A*C*(x*y)^3 + (3*A^2*C^2-2*B*D)*(x*y)^2 +
      (A*B*C*D-A^3*C^3)*(x*y) + (A^2*B*C^2*D-A^2*D^3-B^3*C^2+B^2*D^2) = 0 := by
  linear_combination (-A^2*C^2*D+A^2*C^2*y^2-A*B*C^2*y-3*A*C*x*y^3+
    A*y^5+B^2*C^2-2*B*D*y^2+B*y^4+x^2*y^4) * hx +
    (A^3*C^2*y-A^2*C*D*x-2*A^2*C*x*y^2+A^2*D^2+A^2*D*y^2+A^2*y^4-
    A*B*C*x*y+2*A*B*y^3+B^2*C*x-B^2*D+B^2*y^2) * hy

/-- Paper equation (5), with x=acE², q=bdE², and h=(a³d+bc³)E⁴. -/
def excursionPolynomial (E x q h : R) : R :=
  (1+q-E)*(1+q^3-q*E)^3 + (1+q)^2*x*(1+q^3-q*E)*(q^3-3*q^2-3*q+1+2*q*E) +
    (1+q)^4*(q*x^2+(1-q)^2*h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem eliminate [IsDomain R] (a b c d E P Y : R)
    (hn : b*d*E^2 ≠ 0)
    (hY : b*E*Y^2 = (1-b*d*E^2)*P-a*E)
    (hP : d*E*P^2 = (1-b*d*E^2)*Y-c*E)
    (hE : (1+b*d*E^2)*P*Y = E-1-b*d*E^2) :
    excursionPolynomial E (a*c*E^2) (b*d*E^2) ((a^3*d+b*c^3)*E^4) = 0 := by
  let q := b*d*E^2
  let x := q*Y
  let y := q*P
  let A := d*E*(1-q)
  let B := -a*E*(b*E)*(d*E)^2
  let C := b*E*(1-q)
  let D := -c*E*(d*E)*(b*E)^2
  have hx : x^2 = A*y+B := by
    dsimp [A,B,q,x,y]
    linear_combination b*E*(d*E)^2*hY
  have hy : y^2 = C*x+D := by
    dsimp [C,D,q,x,y]
    linear_combination d*E*(b*E)^2*hP
  have hw : (1+q)*(x*y) = q^2*(E-1-q) := by
    dsimp [x,y,q]
    linear_combination (b*d*E^2)^2*hE
  let w := q^2*(E-1-q)
  let g := 1+q
  have alg : w^4-3*A*C*w^3*g+(3*A^2*C^2-2*B*D)*w^2*g^2+
      (A*B*C*D-A^3*C^3)*w*g^3+(A^2*B*C^2*D-A^2*D^3-B^3*C^2+B^2*D^2)*g^4=0 := by
    dsimp only [w,g]
    rw [← hw]
    linear_combination (1+q)^4*quartic x y A B C D hx hy
  apply mul_left_cancel₀ (pow_ne_zero 5 hn)
  rw [mul_zero]
  convert alg using 1
  dsimp [w,g,A,B,C,D,q,excursionPolynomial]
  ring

end P09.WalkKernel
