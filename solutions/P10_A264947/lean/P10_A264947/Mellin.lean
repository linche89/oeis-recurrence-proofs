import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-! Formal integration by parts on a closed period with logarithmic t-volume.
The functional kills exact forms in the two transverse directions and the
logarithmic derivative. The Laurent monomial calculation keeps the indices integral. -/
namespace P10_A264947.Mellin
open Finset

structure ClosedPeriod (K A : Type*) [Field K] [CommRing A] [Algebra K A] where
  t : Aˣ
  dx : Derivation K A A
  dy : Derivation K A A
  theta : Derivation K A A
  dx_t : dx t = 0
  dy_t : dy t = 0
  theta_t : theta t = t
  integrate : A →ₗ[K] K
  stokes_x : ∀ f : A, integrate (dx f) = 0
  stokes_y : ∀ f : A, integrate (dy f) = 0
  stokes_theta : ∀ f : A, integrate (theta f) = 0

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The eigenvalue of a Laurent monomial under a logarithmic derivation. -/
private lemma deriv_unit (D : Derivation K A A) (u : Aˣ) (c : A) (h : D (u:A) = c*u)
    (e : ℤ) : D ((u^e : Aˣ) : A) = (e:A)*c*((u^e : Aˣ) : A) := by
  have pos (w : Aˣ) (a : A) (hw : D (w:A) = a*w) (k : ℕ) :
      D ((w^k : Aˣ) : A) = (k:A)*a*((w^k : Aˣ) : A) := by
    simp only [Units.val_pow_eq_pow_val]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Derivation.leibniz, hw, ih, Nat.cast_succ]; simp only [smul_eq_mul]; ring
  have inv : D ((u⁻¹:Aˣ):A) = (-c)*((u⁻¹:Aˣ):A) := by
    have hd : D ((u⁻¹:Aˣ):A) = -((u⁻¹:Aˣ):A)^2 • D (u:A) := D.leibniz_of_mul_eq_one u.inv_val
    rw [hd, h, smul_eq_mul]
    calc _ = (-c)*((u⁻¹:Aˣ):A)*(((u⁻¹:Aˣ):A)*(u:A)) := by ring
         _ = _ := by rw [show ((u⁻¹ : Aˣ):A)*(u:A)=1 from u.inv_val, mul_one]
  cases e with
  | ofNat n => simpa using pos u c h n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    simp only [Int.cast_negSucc, Nat.cast_succ] at *
    convert pos u⁻¹ (-c) inv (n+1) using 1; push_cast; ring

private lemma map_int_mul (L : A →ₗ[K] K) (z : ℤ) (f : A) :
    L ((z:A)*f) = (z:K)*L f := by
  simpa only [zsmul_eq_mul] using map_zsmul L z f

/-- The nth moment integrates t^(-n) f against dX∧dy∧dt/t. -/
noncomputable def moment (P : ClosedPeriod K A) (n : ℤ) (f : A) : K :=
  P.integrate (((P.t^(-n) : Aˣ):A)*f)

private lemma moment_add (P : ClosedPeriod K A) (n : ℤ) (a b : A) :
    moment P n (a+b) = moment P n a + moment P n b := by simp [moment, mul_add]

theorem moment_divergence (P : ClosedPeriod K A) (n : ℤ) (x y : A) :
    moment P n (P.dx x + P.dy y) = 0 := by
  have closed (D : Derivation K A A) (hd : D (P.t:A)=0) (hz : ∀ g:A, P.integrate (D g)=0)
      (a : A) : moment P n (D a)=0 := by
    have h := hz (((P.t^(-n) : Aˣ):A)*a)
    have hu := deriv_unit D P.t 0 (by simpa using hd) (-n)
    simp only [Derivation.leibniz, hu, mul_zero, zero_mul, smul_eq_mul, add_zero] at h
    exact h
  rw [moment_add, closed P.dx P.dx_t P.stokes_x, closed P.dy P.dy_t P.stokes_y, add_zero]

theorem moment_theta (P : ClosedPeriod K A) (n : ℤ) (f : A) :
    moment P n (P.theta f) = (n:K)*moment P n f := by
  have hu := deriv_unit P.theta P.t 1 (by simpa using P.theta_t) (-n)
  have h := P.stokes_theta (((P.t^(-n) : Aˣ):A)*f)
  let s : A := ((P.t^(-n) : Aˣ):A)
  have d : P.theta (s*f) = s*P.theta f - (n:A)*(s*f) := by
    rw [Derivation.leibniz]
    change s * P.theta f + f*P.theta ((P.t^(-n) : Aˣ):A) = _
    rw [hu, Int.cast_neg]; dsimp [s]; ring
  rw [d, map_sub, map_int_mul] at h
  exact sub_eq_zero.mp h

theorem moment_theta_iter (P : ClosedPeriod K A) (n : ℤ) (k : ℕ) (f : A) :
    moment P n (P.theta^[k] f) = (n:K)^k*moment P n f := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', moment_theta, ih, pow_succ]; ring

theorem moment_shift (P : ClosedPeriod K A) (n e : ℤ) (f : A) :
    moment P n (((P.t^e : Aˣ):A)*f) = moment P (n-e) f := by
  unfold moment
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add, show -n+e = -(n-e) by omega]

/-- Ordinary t-derivative t⁻¹ theta. The shift by one is caused by the logarithmic volume. -/
noncomputable def dt (P : ClosedPeriod K A) (f : A) : A := ((P.t⁻¹:Aˣ):A) * P.theta f

theorem moment_dt (P : ClosedPeriod K A) (n : ℤ) (f : A) :
    moment P n (dt P f) = ((n:K)+1)*moment P (n+1) f := by
  unfold dt
  rw [← zpow_neg_one P.t, moment_shift, show n-(-1) = n+1 by omega, moment_theta, Int.cast_add, Int.cast_one]

def rising (n : ℤ) (k : ℕ) : K := ∏ i ∈ range k, ((n:K)+(i:K)+1)

theorem moment_dt_iter (P : ClosedPeriod K A) (n : ℤ) (k : ℕ) (f : A) :
    moment P n ((dt P)^[k] f) = rising n k * moment P (n+k) f := by
  induction k generalizing f with
  | zero => simp [rising]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, moment_dt]
    simp only [rising, prod_range_succ, Int.cast_add, Int.cast_natCast, Nat.cast_succ]
    rw [show n+(k+1:ℤ)=n+k+1 by omega]
    ring

theorem moment_sum {ι} [Fintype ι] (P : ClosedPeriod K A) (n : ℤ) (f : ι→A) :
    moment P n (∑ i, f i) = ∑ i, moment P n (f i) := by simp [moment, mul_sum, map_sum]

theorem moment_coeff (P : ClosedPeriod K A) (n e z : ℤ) (f : A) :
    moment P n ((z:A)*(((P.t^e:Aˣ):A)*f)) = (z:K)*moment P (n-e) f := by
  rw [← moment_shift, moment, mul_left_comm, map_int_mul]; rfl

/-- Ordinary-derivative Mellin recurrence for a bivariate coefficient array. -/
theorem ordinary_recurrence (P : ClosedPeriod K A) {o d : ℕ} (c : Fin o → Fin d → ℤ)
    (f x y : A) (cert : (∑ i, ∑ j, (c i j:A) *
      (((P.t^(j.val:ℤ):Aˣ):A)*((dt P)^[i.val] f))) = P.dx x+P.dy y) (n : ℤ) :
    (∑ i, ∑ j, (c i j:K)*rising (n-j.val) i.val * moment P (n-j.val+i.val) f) = 0 := by
  have h := congrArg (moment P n) cert
  simp only [moment_sum, moment_coeff, moment_dt_iter, moment_divergence] at h
  simpa only [mul_assoc] using h

/-- An Euler operator of t-degree d in forward-shift order. Its jth recurrence coefficient
is the kth coefficient of t^(d-j) evaluated at n+j and summed over k. -/
theorem theta_recurrence (P : ClosedPeriod K A) {o d : ℕ} (c : Fin (d+1) → Fin o → ℤ)
    (f x y : A) (cert : (∑ j, ∑ k, (c j k:A) *
      (((P.t^((d-j.val:ℕ):ℤ):Aˣ):A)*(P.theta^[k.val] f))) = P.dx x+P.dy y) (n : ℕ) :
    (∑ j, (∑ k, (c j k:K)*((n:K)+j.val)^k.val) * moment P (n+j.val) f) = 0 := by
  have h := congrArg (moment P ((n:ℤ)+d)) cert
  simp only [moment_sum, moment_coeff, moment_theta_iter, moment_divergence] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  have e : (n:ℤ)+d-((d-j.val:ℕ):ℤ) = n+j.val := by omega
  rw [sum_mul, e, Int.cast_add, Int.cast_natCast, Int.cast_natCast]
  refine sum_congr rfl fun _ _ => ?_
  ring

end P10_A264947.Mellin
