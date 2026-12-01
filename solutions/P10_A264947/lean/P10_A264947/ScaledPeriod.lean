import P10_A264947.Mellin

namespace P10_A264947.Mellin
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Incorporate the constant Jacobian and orbit-size normalization into
the Haar functional, preserving all three Stokes equations. -/
noncomputable def ClosedPeriod.scaled (P : ClosedPeriod K A) (c : K) : ClosedPeriod K A :=
  { P with integrate := c • P.integrate
           stokes_x := fun f => by simp [P.stokes_x]
           stokes_y := fun f => by simp [P.stokes_y]
           stokes_theta := fun f => by simp [P.stokes_theta] }

theorem moment_scaled (P : ClosedPeriod K A) (c : K) (n : ℤ) (f : A) :
    moment (P.scaled c) n f = c*moment P n f := rfl

end P10_A264947.Mellin
