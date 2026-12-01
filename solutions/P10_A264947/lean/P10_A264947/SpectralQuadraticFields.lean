import P10_A264947.QuadraticChartField
import P10_A264947.Type211Connection
import P10_A264947.Type31Chart
import P10_A264947.Type22ConnectionData

namespace P10_A264947.QuadraticChart
open Type4.RationalChart

/-- Each archived radicand already fails the quartic square identity on the
integer line y=2, t=3. -/
theorem nonsquare211 (z : F) : z^2 ≠ Type211.Connection.delta.eval chartVars :=
  nonsquare _ 2 3 (by native_decide) (by native_decide) z

theorem nonsquare31 (z : F) : z^2 ≠ Type31.model.delta.eval chartVars :=
  nonsquare _ 2 3 (by native_decide) (by native_decide) z

theorem nonsquare22 (z : F) : z^2 ≠ Type22.delta.eval chartVars :=
  nonsquare _ 2 3 (by native_decide) (by native_decide) z

instance : Fact (∀ z : F, z^2 ≠ Type211.Connection.delta.eval chartVars + 0*z) :=
  ⟨by simpa using nonsquare211⟩

instance : Fact (∀ z : F, z^2 ≠ Type31.model.delta.eval chartVars + 0*z) :=
  ⟨by simpa using nonsquare31⟩

instance : Fact (∀ z : F, z^2 ≠ Type22.delta.eval chartVars + 0*z) :=
  ⟨by simpa using nonsquare22⟩

end P10_A264947.QuadraticChart
