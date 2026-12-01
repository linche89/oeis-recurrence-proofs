import P09_A215562.Inner
import P09_A215562.RowSeries

namespace P09.WalkKernel
open PowerSeries Finset

private abbrev S := PowerSeries WalkWeights
private abbrev T := PowerSeries S

noncomputable def core (d q k : ℕ) : ℚ :=
  ∑ i ∈ range (k+1), (d.choose i : ℚ)*2^i*negBin q (k-i)

/-- Coefficient before extracting the four diagonal letter weights.
Here N=K+1, j counts the last two summands of the root equation, and k counts
the choices of the third summand. -/
noncomputable def innerTerm (m K j k l : ℕ) : S :=
  let N := K+1
  let r := N-j
  let t := j-k
  ((m+1:ℕ):S) * (N.choose j : S) * (j.choose k : S) *
    algebraMap ℚ S (core r (2*r+3*j) (K-l)) *
    ((m.choose l : S) * xMark^(r+2*t)*hMark^k*qMark^(t+(K-l))*
      (1+qMark)^(m+1)*(1-qMark)^(2*(l+1))*(invOfUnit (1-qMark) 1)^(4*r+8*t+6*k))

private noncomputable def hom : PowerSeries ℚ →+* T :=
  (rescale qMark).comp (PowerSeries.map (algebraMap ℚ S))

private theorem hom_coeff (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (hom f) = qMark^k * algebraMap ℚ S (coeff k f) := by simp [hom]

private theorem hom_X : hom X = C qMark*X := by simp [hom, rescale_X]

private theorem hom_inv : hom ((1-X : PowerSeries ℚ)⁻¹) = innerInv := by
  let V : T := 1-C qMark*X
  have hv : hom (1-X) = V := by rw [map_sub, map_one, hom_X]
  have h : V * hom ((1-X : PowerSeries ℚ)⁻¹) = 1 := by
    rw [← hv, ← map_mul, PowerSeries.mul_inv_cancel _ (by simp), map_one]
  have hh : V*innerInv = 1 := mul_invOfUnit V 1 (by simp [V])
  calc
    _ = (V*innerInv)*hom ((1-X : PowerSeries ℚ)⁻¹) := by rw [hh,one_mul]
    _ = _ := by rw [mul_right_comm, h, one_mul]

private theorem radial_core (r d k : ℕ) :
    coeff k ((1+2*C qMark*X : T)^r * innerInv^d) =
      qMark^k * algebraMap ℚ S (core r d k) := by
  have v := hom_coeff ((1+2*X : PowerSeries ℚ)^r*((1-X : PowerSeries ℚ)⁻¹)^d) k
  simp only [map_mul, map_pow, map_add, map_one, map_ofNat, hom_X, hom_inv, P09.term_coeff] at v
  simpa only [core, mul_assoc] using v

private lemma coeff_linear (s : S) (m l : ℕ) :
    coeff l ((1+C s*X : T)^m) = (m.choose l:S)*s^l := by
  have b : coeff l ((1+X : T)^m) = (m.choose l:S) := by
    simpa only [← Polynomial.coe_X, ← Polynomial.coe_one, ← Polynomial.coe_add,
      ← Polynomial.coe_pow, Polynomial.coeff_coe] using Polynomial.coeff_one_add_X_pow S m l
  have e := coeff_rescale ((1+X : T)^m) s l
  rw [map_pow (rescale s), map_add (rescale s), map_one, rescale_X, b, mul_comm (s^l)] at e
  exact e

private theorem deriv_binom {R : Type*} [CommRing R] (b c : R) (m : ℕ) :
    derivative R (C b * (1 + C c * X)^(m+1)) =
      C (((m+1:ℕ):R)*b*c) * (1+C c*X)^m := by
  have pr (f g : PowerSeries R) : derivative R (f*g) = f*derivative R g+g*derivative R f :=
    (derivative R).leibniz f g
  rw [pr, PowerSeries.derivative_pow]
  simp only [Nat.add_sub_cancel, map_add, PowerSeries.derivative_one, pr, PowerSeries.derivative_X,
    PowerSeries.derivative_C, mul_one, mul_zero, add_zero, zero_add, map_mul, map_natCast,
    Nat.cast_succ, map_one]
  ring

private lemma innerH_der (m : ℕ) : derivative S (innerH (m+1)) =
    C (((m+1:ℕ):S)*(1+qMark)^(m+1)*(1-qMark)^2) *
      (1+C ((1-qMark)^2)*X)^m :=
  deriv_binom _ _ _

private lemma innerG_pow (N : ℕ) : innerG^N =
    ∑ j ∈ range (N+1), ∑ k ∈ range (j+1),
      C ((N.choose j:S)*(j.choose k:S)*innerAlpha^(N-j)*innerBeta^(j-k)*innerGamma^k) *
        ((1+2*C qMark*X)^(N-j)*innerInv^(2*(N-j)+3*j)) := by
  unfold innerG
  rw [add_comm, add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, ←map_pow, add_comm innerBeta innerGamma, add_pow, map_sum]
  simp only [Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, map_natCast, mul_pow, ←pow_mul, pow_add]
  ring

/-- All coefficients needed for the second Lagrange inversion, as finite
binomial sums. -/
theorem inner_coeff (m K : ℕ) :
    coeff K (derivative S (innerH (m+1)) * innerG^(K+1)) =
      ∑ j ∈ range (K+2), ∑ k ∈ range (j+1), ∑ l ∈ range (K+1), innerTerm m K j k l := by
  rw [innerH_der, innerG_pow]
  simp only [Finset.mul_sum, map_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  let A : S := ((m+1:ℕ):S)*(1+qMark)^(m+1)*(1-qMark)^2
  let B : S := ((K+1).choose j:S)*(j.choose k:S)*innerAlpha^(K+1-j)*innerBeta^(j-k)*innerGamma^k
  let F : T := (1+C ((1-qMark)^2)*X)^m
  let G : T := (1+2*C qMark*X)^(K+1-j)*innerInv^(2*(K+1-j)+3*j)
  change coeff K (C A*F*(C B*G)) = _
  rw [show C A*F*(C B*G)= C (A*B)*(F*G) by rw [map_mul C A B];ring, coeff_C_mul, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  dsimp only [F,G]
  rw [coeff_linear, radial_core]
  dsimp only [A,B,innerTerm,innerAlpha,innerBeta,innerGamma]
  simp only [mul_pow, pow_add, pow_mul]
  ring

end P09.WalkKernel
