import P10_A264947.RowSpectrum
import Mathlib.Tactic

namespace P10_A264947.RegularSpectrum

variable {K : Type*} [CommRing K]

/-- Discriminant of u⁴ − e u² − 2 f u − 3. -/
def disc (e f : K) : K := -16*(3*e^4-e^3*f^2+72*e^2-108*e*f^2+27*f^4+432)

/-- Numerator of the reciprocal derivative in the quartic quotient. -/
def bez (e f u : K) : K :=
  -8*e^3*f-288*e*f+216*f^3 +
  u*(-8*e^4-144*e^2+168*e*f^2-576) + u^2*(-8*e^2*f+288*f) +
  u^3*(8*e^3+96*e-144*f^2)

/-- Bézout identity at a root. Nonvanishing of the discriminant forces a simple root. -/
theorem bezout_root (e f u : K) (h : u^4 = e*u^2+2*f*u+3) :
    bez e f u * (4*u^3-2*e*u-2*f) = disc e f := by
  unfold bez disc
  linear_combination (-16*e^4-384*e^2+384*e*f^2+
    u^2*(32*e^3+384*e-576*f^2)+u*(-32*e^2*f+1152*f)-2304)*h

end P10_A264947.RegularSpectrum
