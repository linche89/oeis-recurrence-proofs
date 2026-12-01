import P09_A215562.ImplicitSeries

namespace P09.WalkKernel
open PowerSeries

private abbrev S := PowerSeries WalkWeights

noncomputable def innerAlpha : S := xMark * (invOfUnit (1-qMark) 1)^4
noncomputable def innerBeta : S := qMark * xMark^2 * (invOfUnit (1-qMark) 1)^8
noncomputable def innerGamma : S := hMark * (invOfUnit (1-qMark) 1)^6
noncomputable def innerInv : PowerSeries S := invOfUnit (1-C qMark*X) 1

/-- The right side of the inner fixed point equation as a series in the root variable. -/
noncomputable def innerG : PowerSeries S :=
  C innerAlpha * (1+2*C qMark*X) * innerInv^2 + C (innerBeta+innerGamma)*innerInv^3

/-- Test series whose value at W is the outer integrand phi^p. -/
noncomputable def innerH (p : ℕ) : PowerSeries S :=
  C ((1+qMark)^p) * (1+C ((1-qMark)^2)*X)^p

end P09.WalkKernel
