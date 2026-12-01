import P09_A215562.HeightSeries
import P08_A215570.Lagrange

namespace P09.WalkKernel

open PowerSeries
private abbrev PS := PowerSeries WalkWeights

/-- The length-marked invariants x=ac z², q=bd z² and h=(a³d+bc³)z⁴. -/
noncomputable def xMark : PS := markedStep 1 * markedStep 2
noncomputable def qMark : PS := markedStep 0 * markedStep 3
noncomputable def hMark : PS := markedStep 1^3 * markedStep 3 + markedStep 0 * markedStep 2^3

private noncomputable abbrev E : PS := heightSeries 0
private noncomputable abbrev U : PS := X*E

private lemma E_const : constantCoeff E = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [E, heightSeries, kernelLayer, WeightedWalk.layer]

private lemma U_linear : IsUnit (coeff 1 U) := by
  change IsUnit (coeff (0+1) (X*E))
  rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, E_const]
  exact isUnit_one

private noncomputable def reversedLength : PS := U.substInvOfIsUnit U_linear
private lemma hasRev : HasSubst reversedLength := HasSubst.substInvOfIsUnit _ _
private lemma hasU : HasSubst U := HasSubst.of_constantCoeff_zero
  (show constantCoeff U = 0 by simp [U])

/-- Reversing zE removes its powers from the marked parameters in the excursion equation. -/
noncomputable def phi : PS := E.subst reversedLength

theorem phi_subst : phi.subst U = E := by
  rw [phi, subst_comp_subst_apply hasRev hasU,
    show reversedLength.subst U = X from subst_substInvOfIsUnit_left U (by simp [U]) U_linear]
  simp

theorem phi_algebraic : excursionPolynomial phi xMark qMark hMark = 0 := by
  let ev : PS →ₐ[WalkWeights] PS := substAlgHom hasRev
  have ev_eq (f : PS) : ev f = f.subst reversedLength := congrFun (coe_substAlgHom hasRev) f
  have eu : ev U = X := (ev_eq U).trans (subst_substInvOfIsUnit_right U (by simp [U]) U_linear)
  have step (i : Fin 4) : ev (markedStep i*E) = markedStep i := by
    rw [show markedStep i*E = U*C (MvPolynomial.X i) by dsimp [markedStep,U]; ring,
      map_mul, eu]
    simp [ev_eq, markedStep, subst_C]; rfl
  have ec := congrArg ev height_excursion_equation
  change ev (excursionPolynomial E _ _ _) = ev 0 at ec
  have hx : markedStep 1 * markedStep 2 * E^2 = (markedStep 1*E)*(markedStep 2*E) := by ring
  have hq : markedStep 0 * markedStep 3 * E^2 = (markedStep 0*E)*(markedStep 3*E) := by ring
  have hh : (markedStep 1^3*markedStep 3 + markedStep 0*markedStep 2^3)*E^4 =
      (markedStep 1*E)^3*(markedStep 3*E)+(markedStep 0*E)*(markedStep 2*E)^3 := by ring
  rw [hx,hq,hh] at ec
  have evE : ev E=phi := ev_eq E
  have em (f x q h : PS) : ev (excursionPolynomial f x q h) =
      excursionPolynomial (ev f) (ev x) (ev q) (ev h) := by
    simp only [excursionPolynomial, map_add, map_mul, map_sub, map_pow, map_one, map_ofNat]
  have ex : ev ((markedStep 1*E)*(markedStep 2*E)) = xMark := by rw [map_mul, step, step]; rfl
  have eq : ev ((markedStep 0*E)*(markedStep 3*E)) = qMark := by rw [map_mul, step, step]; rfl
  have eh : ev ((markedStep 1*E)^3*(markedStep 3*E)+(markedStep 0*E)*(markedStep 2*E)^3) = hMark := by
    rw [map_add, map_mul, map_pow, step, step, map_mul, map_pow, step, step]; rfl
  rw [em, evE, ex, eq, eh, map_zero] at ec
  exact ec


@[simp] theorem marked_const : constantCoeff (markedStep i) = 0 := by simp [markedStep]
@[simp] theorem q_const : constantCoeff qMark = 0 := by simp [qMark]
@[simp] theorem x_const : constantCoeff xMark = 0 := by simp [xMark]
@[simp] theorem h_const : constantCoeff hMark = 0 := by simp [hMark]

@[simp] theorem phi_const : constantCoeff phi = 1 := by
  have e := congrArg (constantCoeff (R := WalkWeights)) phi_algebraic
  have h : 1-constantCoeff phi = 0 := by simpa [excursionPolynomial] using e
  exact (sub_eq_zero.mp h).symm

private noncomputable abbrev inv1 (s : PS) := invOfUnit s 1

/-- The series W=v/q has no inverse powers of the weight q. -/
noncomputable def W : PS := (phi*inv1 (1+qMark)-1)*(inv1 (1-qMark))^2

@[simp] theorem W_const : constantCoeff W = 0 := by simp [W, inv1]

theorem phi_eq_W : phi = (1+qMark)*(1+(1-qMark)^2*W) := by
  have hu : (1+qMark)*inv1 (1+qMark) = 1 := mul_invOfUnit _ _ (by simp)
  have hv : (1-qMark)*inv1 (1-qMark) = 1 := mul_invOfUnit _ _ (by simp)
  symm
  calc
    _ = (1+qMark)*(1+((1-qMark)*inv1 (1-qMark))^2*(phi*inv1 (1+qMark)-1)) := by
      dsimp only [W]; ring
    _ = phi*((1+qMark)*inv1 (1+qMark)) := by rw [hv]; ring
    _ = _ := by rw [hu, mul_one]

/-- Cleared form of the second implicit equation. -/
def wResidual {S : Type*} [CommRing S] (x q h w : S) : S :=
  w*(1-q)^8*(1-q*w)^3 - x*(1-q)^4*(1-q*w)*(1+2*q*w) - q*x^2 - (1-q)^2*h

private theorem transform {S : Type*} [CommRing S] (x q h w : S) :
    excursionPolynomial ((1+q)*(1+(1-q)^2*w)) x q h = -(1+q)^4*wResidual x q h w := by
  unfold excursionPolynomial wResidual
  ring

theorem W_cleared : wResidual xMark qMark hMark W = 0 := by
  have he := phi_algebraic
  rw [phi_eq_W, transform] at he
  have hn : (1+qMark : PS) ≠ 0 := by
    intro hh
    apply (one_ne_zero : (1 : WalkWeights) ≠ 0)
    simpa using congrArg (constantCoeff (R := WalkWeights)) hh
  exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hn))

/-- A second solution over the same series ring agrees coefficientwise
because the divided difference of the defining polynomial has constant term one. -/
theorem W_unique (w : PS) (hw : wResidual xMark qMark hMark w = 0) : w = W := by
  let q := qMark; let x := xMark; let r := 1-q
  let divDiff := (r^8-q*x*r^4) + (-3*q*r^8+2*q^2*x*r^4)*(w+W) +
    3*q^2*r^8*(w^2+w*W+W^2) - q^3*r^8*(w^3+w^2*W+w*W^2+W^3)
  have hd : constantCoeff divDiff = 1 := by simp [divDiff,r,q,x]
  have hn : divDiff ≠ 0 := by
    intro he; rw [he, map_zero] at hd; exact zero_ne_one hd
  have hdiff : (w-W)*divDiff = wResidual xMark qMark hMark w-wResidual xMark qMark hMark W := by
    dsimp only [divDiff,wResidual,q,x,r]; ring
  rw [hw,W_cleared,sub_self] at hdiff
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hn)

/-- The pole-free fixed point used in the multi-parameter Lagrange extraction. -/
theorem W_fixed :
    W = xMark*(invOfUnit (1-qMark) 1)^4 * (1+2*qMark*W)*(invOfUnit (1-qMark*W) 1)^2 +
      (qMark*xMark^2*(invOfUnit (1-qMark) 1)^8+hMark*(invOfUnit (1-qMark) 1)^6)*
        (invOfUnit (1-qMark*W) 1)^3 := by
  let q := qMark; let x := xMark; let h := hMark
  let r := 1-q; let u := 1-q*W; let I := inv1 r; let J := inv1 u
  have ri : r*I=1 := mul_invOfUnit _ _ (by simp [r,q])
  have uj : u*J=1 := mul_invOfUnit _ _ (by simp [u,q])
  have nr : r ≠ 0 := by intro he; rw [he,zero_mul] at ri; exact zero_ne_one ri
  have nu : u ≠ 0 := by intro he; rw [he,zero_mul] at uj; exact zero_ne_one uj
  change W = x*I^4*(1+2*q*W)*J^2 + (q*x^2*I^8+h*I^6)*J^3
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 8 nr) (pow_ne_zero 3 nu))
  calc
    _ = x*r^4*u*(1+2*q*W)+q*x^2+r^2*h := by
      dsimp only [x,q,h,r,u]
      have he := W_cleared
      dsimp only [wResidual] at he
      linear_combination he
    _ = x*r^4*u*(1+2*q*W)*(r*I)^4*(u*J)^2 +
        q*x^2*(r*I)^8*(u*J)^3 + r^2*h*(r*I)^6*(u*J)^3 := by rw [ri,uj]; ring
    _ = _ := by ring

/-- The outer Lagrange identity for every length of the actual four-step walk. -/
theorem height_zero_lagrange (L : ℕ) :
    ((L : WalkWeights)+1)*MvPolynomial.map (Nat.castRingHom ℚ) (kernelLayer L 0) =
      coeff L (phi^(L+1)) := by
  have he : U = X*phi.subst U := by rw [phi_subst]
  simpa only [U,E,coeff_succ_X_mul,heightSeries,coeff_mk] using
    P08.lagrange_coeff phi U phi_const he L

/-- A single diagonal of the implicit series gives the original word count
at every multiplicity, with the Lagrange denominator cleared. -/
theorem ballot_lagrange_diagonal (n : ℕ) :
    ((4*n : ℕ)+1 : ℚ) * (a n : ℚ) =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n))
        (coeff (4*n) (phi^(4*n+1))) := by
  rw [← height_zero_lagrange, a_eq_kernelCoeff]
  rw [show ((4*n : ℕ) : WalkWeights)+1 = MvPolynomial.C (((4*n : ℕ) : ℚ)+1) by
    rw [map_add, map_natCast, map_one]]
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  rfl

end P09.WalkKernel
