import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The excursion series for jumps +2, +1, −1 and −2. Translating the height
recurrence by one level creates two boundary terms. Subtracting the corresponding
two multiples of the original solution gives a homogeneous system whose
coefficients vanish by induction on path length.
-/

namespace P08.WalkKernel

open PowerSeries
variable {R : Type*} [CommRing R]

private def prev {S : Type*} [Zero S] (F : ℕ → S) : ℕ → S
  | 0 => 0
  | h+1 => F h

/-- A homogeneous height recurrence with one length marker in every term
has only the zero solution. -/
private theorem homogeneous (a b c d : R) (g : ℕ → PowerSeries R)
    (h0 : g 0 = X*C c*g 1 + X*C d*g 2)
    (h1 : g 1 = X*C b*g 0 + X*C c*g 2 + X*C d*g 3)
    (hs : ∀ h, g (h+2) = X*C a*g h + X*C b*g (h+1) + X*C c*g (h+3) + X*C d*g (h+4)) :
    ∀ h, g h = 0 := by
  have hc : ∀ k h, coeff k (g h) = 0 := by
    intro k
    induction k with
    | zero =>
      intro h
      cases h with
      | zero => rw [h0]; simp [mul_assoc]
      | succ h =>
        cases h with
        | zero => rw [h1]; simp [mul_assoc]
        | succ h => rw [hs h]; simp [mul_assoc]
    | succ k ih =>
      intro h
      cases h with
      | zero => rw [h0]; simp [mul_assoc, ih]
      | succ h =>
        cases h with
        | zero => rw [h1]; simp [mul_assoc, ih]
        | succ h => rw [hs h]; simp [mul_assoc, ih]
  intro h
  ext k
  simp [hc]

private theorem ladder {S : Type*} [CommRing S] (a b c d : S) (F : ℕ → S)
    (h0 : F 0 = 1+c*F 1+d*F 2) (h1 : F 1 = b*F 0+c*F 2+d*F 3)
    (hs : ∀ h, F (h+2) = a*F h+b*F (h+1)+c*F (h+3)+d*F (h+4))
    (unique : ∀ g : ℕ → S, g 0 = c*g 1+d*g 2 → g 1 = b*g 0+c*g 2+d*g 3 →
      (∀ h, g (h+2) = a*g h+b*g (h+1)+c*g (h+3)+d*g (h+4)) → ∀ h, g h = 0) :
    let E := F 0
    let B := a*E
    let P := b*E+B*(c*E+d*F 1)
    ∀ h, F (h+1) = P*F h + B*prev F h := by
  dsimp only
  let B := a*F 0
  let P := b*F 0 + B*(c*F 0+d*F 1)
  let g h := F (h+1) - P*F h - B*prev F h
  have g0 : g 0 = c*g 1+d*g 2 := by
    dsimp [g,prev]
    have hP : b*F 0 - P + B*(c*F 0+d*F 1) = 0 := by dsimp [P]; ring
    linear_combination h1 - P*h0 + hP
  have g1 : g 1 = b*g 0+c*g 2+d*g 3 := by
    dsimp [g,prev]
    linear_combination hs 0 - P*h1 - B*h0
  have gs h : g (h+2) = a*g h + b*g (h+1) + c*g (h+3) + d*g (h+4) := by
    cases h with
    | zero =>
      dsimp [g,prev]
      linear_combination hs 1 - P*hs 0 - B*h1
    | succ h =>
      dsimp [g,prev]
      linear_combination hs (h+2) - P*hs (h+1) - B*hs h
  intro h
  have e := unique g g0 g1 gs h
  change F (h+1) = P*F h + B*prev F h
  exact sub_eq_zero.mp (by simpa only [g, sub_sub] using e)

/-- The excursion series satisfies the quartic-kernel elimination equation
over any commutative coefficient ring. -/
theorem excursion_equation (aw bw cw dw : R) (F : ℕ → PowerSeries R)
    (h0 : F 0 = 1+X*C cw*F 1+X*C dw*F 2)
    (h1 : F 1 = X*C bw*F 0+X*C cw*F 2+X*C dw*F 3)
    (hs : ∀ h, F (h+2) = X*C aw*F h+X*C bw*F (h+1)+X*C cw*F (h+3)+X*C dw*F (h+4)) :
    let a := X*C aw; let b := X*C bw; let c := X*C cw; let d := X*C dw
    let E := F 0
    (1-E+a*d*E^2)*(1-a*d*E^2)^2 + b*c*E^2*(1+a*d*E^2) + (a*c^2+d*b^2)*E^3 = 0 := by
  let a := X*C aw; let b := X*C bw; let c := X*C cw; let d := X*C dw
  let E := F 0
  let P := b*E+a*E*(c*E+d*F 1)
  let T := 1-a*d*E^2
  let W := b*E+a*c*E^2
  have l := ladder a b c d F h0 h1 hs (homogeneous aw bw cw dw)
  have f1 : F 1 = P*E := by simpa [E,P,prev] using l 0
  have f2 : F 2 = P*F 1 + a*E*E := by exact l 1
  have pt : P*T = W := by
    dsimp [T,W]
    calc
      _ = P - a*d*E*(P*E) := by ring
      _ = _ := by rw [← f1]; dsimp [P]; ring
  change (1-E+a*d*E^2)*T^2 + b*c*E^2*(1+a*d*E^2)+(a*c^2+d*b^2)*E^3 = 0
  have eq : 1-E+a*d*E^2 + c*P*E+d*P^2*E = 0 := by
    change E = 1+c*F 1+d*F 2 at h0
    rw [f2, f1] at h0
    linear_combination -h0
  have cleared : (1-E+a*d*E^2)*T^2 + c*W*E*T+d*W^2*E = 0 := by
    rw [← pt]
    linear_combination T^2*eq
  convert cleared using 1
  dsimp [T,W]
  ring

/-- The two middle step weights factor in the Lagrange series. -/
noncomputable def phi (aw bw cw dw : R) : PowerSeries R :=
  let a := X*C aw; let b := X*C bw; let c := X*C cw; let d := X*C dw
  let T := a*d
  (1+T) + (b+a*c)*(c+d*b)*(invOfUnit (1-T) 1)^2

@[simp] theorem phi_const (aw bw cw dw : R) : constantCoeff (phi aw bw cw dw) = 1 := by
  simp [phi]

/-- Composing the factored Lagrange series with U=zE recovers E. -/
theorem phi_subst (aw bw cw dw : R) (E : PowerSeries R)
    (he : let a := X*C aw; let b := X*C bw; let c := X*C cw; let d := X*C dw
      (1-E+a*d*E^2)*(1-a*d*E^2)^2 + b*c*E^2*(1+a*d*E^2)+(a*c^2+d*b^2)*E^3 = 0) :
    (phi aw bw cw dw).subst (X*E) = E := by
  let U := X*E
  let a := X*C aw; let b := X*C bw; let c := X*C cw; let d := X*C dw
  let T := a*d
  let I := invOfUnit (1-T) 1
  have hc : PowerSeries.constantCoeff U = 0 := by simp [U]
  have hu : HasSubst U := HasSubst.of_constantCoeff_zero hc
  let ev : PowerSeries R →ₐ[R] PowerSeries R := substAlgHom hu
  have ev_apply (p : PowerSeries R) : ev p = p.subst U := congrFun (coe_substAlgHom hu) p
  have evw (w : R) : ev (X*C w) = X*C w*E := by
    rw [ev_apply]
    rw [subst_mul hu, subst_X hu, subst_C]
    change (X*E)*C w = (X*C w)*E
    ring
  have eT : ev T = a*d*E^2 := by change ev (a*d) = _; rw [map_mul,evw,evw]; ring
  have hi : (1-a*d*E^2)*ev I = 1 := by
    have hi' : (1-T)*I = 1 := mul_invOfUnit _ _ (by simp [T,a,d])
    have e := congrArg ev hi'
    simpa only [map_mul, map_sub, map_one, eT] using e
  change (phi aw bw cw dw).subst U = E
  rw [← ev_apply]
  change ev ((1+T)+(b+a*c)*(c+d*b)*I^2) = E
  simp only [map_add, map_mul, map_one, map_pow, eT]
  rw [evw,evw,evw,evw]
  change (1+a*d*E^2)+(b*E+a*E*(c*E))*(c*E+d*E*(b*E))*ev I^2 = E
  change (1-E+a*d*E^2)*(1-a*d*E^2)^2 + b*c*E^2*(1+a*d*E^2)+(a*c^2+d*b^2)*E^3 = 0 at he
  linear_combination (ev I)^2 * he -
    (1-E+a*d*E^2)*((1-a*d*E^2)*ev I+1)*hi

end P08.WalkKernel
