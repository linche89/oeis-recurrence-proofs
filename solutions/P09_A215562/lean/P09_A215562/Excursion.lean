import P09_A215562.Elimination
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

namespace P09.WalkKernel

open PowerSeries

private def prev {R : Type*} [Zero R] (F : ℕ → R) : ℕ → R
  | 0 => 0
  | h+1 => F h

/-- Every nonzero term in the homogeneous recurrence has positive length. -/
private theorem homogeneous {R : Type*} [CommRing R] (a b c d : R) (g : ℕ → PowerSeries R)
    (h0 : g 0 = X*C c*g 1+X*C d*g 3)
    (h1 : g 1 = X*C a*g 0+X*C c*g 2+X*C d*g 4)
    (h2 : g 2 = X*C a*g 1+X*C c*g 3+X*C d*g 5)
    (hs : ∀ i, g (i+3) = X*C b*g i + X*C a*g (i+2)+X*C c*g (i+4)+X*C d*g (i+6)) :
    ∀ h, g h = 0 := by
  have hc : ∀ L h, coeff L (g h) = 0 := by
    intro L
    induction L with
    | zero =>
      intro h; match h with
      | 0 => rw [h0]; simp [mul_assoc]
      | 1 => rw [h1]; simp [mul_assoc]
      | 2 => rw [h2]; simp [mul_assoc]
      | k+3 => rw [hs k]; simp [mul_assoc]
    | succ L ih =>
      intro h; match h with
      | 0 => rw [h0]; simp [mul_assoc, ih]
      | 1 => rw [h1]; simp [mul_assoc, ih]
      | 2 => rw [h2]; simp [mul_assoc, ih]
      | k+3 => rw [hs k]; simp [mul_assoc, ih]
  intro h
  ext k
  simp [hc]

/-- Subtract three multiples of the shifted recurrence from its translate.
The three boundary equations determine the three ladder coefficients. -/
private theorem ladder {R : Type*} [CommRing R] (a b c d : R) (F : ℕ → R)
    (h0 : F 0 = 1+c*F 1+d*F 3) (h1 : F 1 = a*F 0+c*F 2+d*F 4)
    (h2 : F 2 = a*F 1+c*F 3+d*F 5)
    (hs : ∀ h, F (h+3) = b*F h+a*F (h+2)+c*F (h+4)+d*F (h+6))
    (uniq : ∀ g : ℕ → R, g 0 = c*g 1+d*g 3 → g 1 = a*g 0+c*g 2+d*g 4 →
      g 2 = a*g 1+c*g 3+d*g 5 →
      (∀ h, g (h+3) = b*g h+a*g (h+2)+c*g (h+4)+d*g (h+6)) → ∀ h, g h=0) :
    let E := F 0; let Y := c*E+d*F 2; let T := d*F 1
    let S := b*E; let Q := S*Y; let P := a*E+Q*Y+S*T
    ∀ h, F (h+1) = P*F h + Q*prev F h + S*prev (prev F) h := by
  let E := F 0; let Y := c*E+d*F 2; let T := d*F 1
  let S := b*E; let Q := S*Y; let P := a*E+Q*Y+S*T
  let g h := F (h+1) - P*F h - Q*prev F h - S*prev (prev F) h
  have g0 : g 0 = c*g 1+d*g 3 := by
    dsimp [g,prev]
    have e : -P+a*E+Q*Y+S*T=0 := by dsimp [P]; ring
    linear_combination h1 - P*h0 + e
  have g1 : g 1 = a*g 0+c*g 2+d*g 4 := by
    dsimp [g,prev]
    have e : -Q+S*Y=0 := by dsimp [Q]; ring
    linear_combination h2 - P*h1 - Q*h0 + e
  have g2 : g 2 = a*g 1+c*g 3+d*g 5 := by
    dsimp [g,prev]
    linear_combination hs 0 - P*h2 - Q*h1 - S*h0
  have gs h : g (h+3) = b*g h+a*g (h+2)+c*g (h+4)+d*g (h+6) := by
    match h with
    | 0 => dsimp [g,prev]; linear_combination hs 1 - P*hs 0 - Q*h2 - S*h1
    | 1 => dsimp [g,prev]; linear_combination hs 2 - P*hs 1 - Q*hs 0 - S*h2
    | k+2 => dsimp [g,prev]; linear_combination hs (k+3) - P*hs (k+2) - Q*hs (k+1) - S*hs k
  change ∀ h : ℕ, F (h+1) = P*F h + Q*prev F h + S*prev (prev F) h
  intro h
  have e := uniq g g0 g1 g2 gs h
  dsimp only [g] at e
  linear_combination e

variable {R : Type*} [CommRing R]

/-- A division-free Vieta system and the corresponding sextic factorization
for arbitrary four weights and every length-marked height recurrence. -/
theorem factor_and_vieta (aw bw cw dw : R) (F : ℕ → PowerSeries R)
    (h0 : F 0 = 1+X*C cw*F 1+X*C dw*F 3)
    (h1 : F 1 = X*C aw*F 0+X*C cw*F 2+X*C dw*F 4)
    (h2 : F 2 = X*C aw*F 1+X*C cw*F 3+X*C dw*F 5)
    (hs : ∀ h, F (h+3) = X*C bw*F h+X*C aw*F (h+2)+X*C cw*F (h+4)+X*C dw*F (h+6)) :
    let a := X*C aw; let b := X*C bw; let c := X*C cw; let d := X*C dw
    let E := F 0; let Y := c*E+d*F 2; let T := d*F 1
    let S := b*E; let Q := S*Y; let P := a*E+Q*Y+S*T; let q := b*d*E^2
    b*E*Y^2 = (1-q)*P-a*E ∧ d*E*P^2 = (1-q)*Y-c*E ∧ (1+q)*P*Y = E-1-q ∧
    ∀ u : PowerSeries R, (u^3 - (a*u^4+b*u^6+c*u^2+d))*E =
      (u^3-Y*u^2-T*u-d*E)*(1-P*u-Q*u^2-S*u^3) := by
  let a := X*C aw; let b := X*C bw; let c := X*C cw; let d := X*C dw
  let E := F 0; let Y := c*E+d*F 2; let T := d*F 1
  let S := b*E; let Q := S*Y; let P := a*E+Q*Y+S*T; let q := b*d*E^2
  have l := ladder a b c d F h0 h1 h2 hs (homogeneous aw bw cw dw)
  have e1 : F 1 = P*E := by simpa [prev,P,Q,S,E,Y,T] using l 0
  have e2 : F 2 = P*F 1+Q*E := by simpa [prev,P,Q,S,E,Y,T] using l 1
  have e3 : F 3 = P*F 2+Q*F 1+S*E := l 2
  have t : T = d*P*E := by dsimp only [T]; rw [e1]; ring
  have vp : b*E*Y^2 = (1-q)*P-a*E := by
    have e : P = a*E+Q*Y+S*T := rfl
    rw [t] at e
    dsimp only [Q,S,q] at e ⊢
    linear_combination -e
  have vy : d*E*P^2 = (1-q)*Y-c*E := by
    have y : Y = c*E + d*(P*(P*E)+Q*E) := by dsimp only [Y]; rw [e2,e1]
    dsimp only [Q,S,q] at y ⊢
    linear_combination -y
  have ve : (1+q)*P*Y = E-1-q := by
    change E = 1+c*F 1+d*F 3 at h0
    rw [e3,e1] at h0
    have y : Y=c*E+d*F 2 := rfl
    dsimp only [q,Q,S] at h0 ⊢
    linear_combination -h0 + P*y
  refine ⟨vp, vy, ve, ?_⟩
  intro u
  change (u^3-(a*u^4+b*u^6+c*u^2+d))*E=(u^3-Y*u^2-T*u-d*E)*(1-P*u-Q*u^2-S*u^3)
  rw [t]
  dsimp only [Q,S,q] at vp vy ve ⊢
  linear_combination -u^4*vp - u^2*vy - u^3*ve

end P09.WalkKernel
