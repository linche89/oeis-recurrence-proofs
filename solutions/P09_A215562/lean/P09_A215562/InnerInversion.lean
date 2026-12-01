import P09_A215562.Inner
import P09_A215562.Burmann
import P09_A215562.DiagonalEval

namespace P09.WalkKernel
open PowerSeries Finset
private abbrev S := PowerSeries WalkWeights

/-- Remove one factor of the length variable from a marked parameter. -/
private noncomputable def tail (s : S) : S := mk fun k => coeff (k+1) s

private theorem X_tail (s : S) (h : s.constantCoeff = 0) : X*tail s = s := by
  have e := eq_X_mul_shift_add_const s
  simp [h] at e
  exact e.symm

private noncomputable def base : PowerSeries S :=
  C (tail innerAlpha) * (1+2*C qMark*X) * innerInv^2 +
    C (tail (innerBeta+innerGamma)) * innerInv^3

private theorem innerG_base : innerG = C (X:S)*base := by
  have ha : constantCoeff innerAlpha=0 := by simp [innerAlpha]
  have hb : constantCoeff (innerBeta+innerGamma)=0 := by simp [innerBeta, innerGamma]
  calc innerG = (C (X:S)*C (tail innerAlpha))*(1+2*C qMark*X)*innerInv^2 +
      (C (X:S)*C (tail (innerBeta+innerGamma)))*innerInv^3 := by
        rw [← map_mul, ← map_mul, X_tail innerAlpha ha, X_tail _ hb]; rfl
    _ = _ := by unfold base; ring

private lemma recognize (v j : S) (hj : (1-qMark*v)*j=1)
    (hv : v = innerAlpha*(1+2*qMark*v)*j^2+(innerBeta+innerGamma)*j^3) :
    v=W := by
  let r := 1-qMark
  let t := 1-qMark*v
  let i := invOfUnit (1-qMark) 1
  have ri : r*i=1 := mul_invOfUnit _ _ (by simp [r])
  have tj : t*j=1 := hj
  apply W_unique
  change v*r^8*t^3 - xMark*r^4*t*(1+2*qMark*v)-qMark*xMark^2-r^2*hMark = 0
  have e : v*r^8*t^3 = xMark*r^4*t*(1+2*qMark*v)*(r*i)^4*(t*j)^2 +
      qMark*xMark^2*(r*i)^8*(t*j)^3 + r^2*hMark*(r*i)^6*(t*j)^3 := by
    nth_rw 1 [hv]
    change (xMark*i^4*(1+2*qMark*v)*j^2+(qMark*xMark^2*i^8+hMark*i^6)*j^3)*r^8*t^3 = _
    ring
  rw [e, ri, tj]; ring

private noncomputable def reexpand (U : PowerSeries S) (h : U.constantCoeff=0) :
    PowerSeries S →+* PowerSeries S where
  toFun f := f.subst U
  map_one' := by rw [← map_one (C : S →+* PowerSeries S), subst_C]; exact map_one _
  map_zero' := by
    rw [← map_zero (C : S →+* PowerSeries S), subst_C]
    rfl
  map_mul' f g := subst_mul (HasSubst.of_constantCoeff_zero h) f g
  map_add' f g := subst_add (HasSubst.of_constantCoeff_zero h) f g

/-- Replacing the auxiliary root-counting variable by the length variable gives the
previously defined W. This evaluation uses the uniqueness of its cleared polynomial equation. -/
private theorem root_eval (U : PowerSeries S) (h0 : U.constantCoeff=0)
    (hu : U = X * base.subst U) (p : ℕ) :
    evalAt X (constantCoeff_X) ((innerH p).subst U) = phi^p := by
  let E := evalAt (R := WalkWeights) X constantCoeff_X
  let ev : PowerSeries S →+* S := E.comp (reexpand U h0)
  have evf (f : PowerSeries S) : ev f = E (f.subst U) := by rfl
  have ec (a : S) : ev (C a) = a := by
    rw [evf, subst_C]
    exact evalAt_C _ _ _
  have ex : ev X = E U := by rw [evf, subst_X (HasSubst.of_constantCoeff_zero h0)]
  let v := E U
  let j := ev innerInv
  have e0 : (1-C qMark*(X:PowerSeries S))*innerInv=1 := mul_invOfUnit _ _ (by simp)
  have e1 := congrArg ev e0
  change ev (_ * _) = ev 1 at e1
  simp only [map_mul, map_sub, map_one, ec, ex] at e1
  have hj : (1-qMark*v)*j=1 := e1
  have fixed : v = ev innerG := by
    change E U = _
    conv_lhs => rw [hu]
    rw [map_mul, show E (X:PowerSeries S) = X from evalAt_X _ _, ← evf, innerG_base, map_mul, ec]
  have hfix : v = innerAlpha*(1+2*qMark*v)*j^2+(innerBeta+innerGamma)*j^3 := by
    calc v = ev innerG := fixed
         _ = _ := by simp only [innerG, map_add, map_mul, map_one, map_ofNat, map_pow, ec, ex]; rfl
  have hw := recognize v j hj hfix
  change E ((innerH p).subst U) = phi^p
  rw [← evf, innerH, map_mul, ec, map_pow, map_add, map_one, map_mul, ec, ex]
  change _ * (1+(1-qMark)^2*v)^p = _
  rw [hw, ← mul_pow, ← phi_eq_W]

/-- Finite Lagrange--Bürmann formula for the actual excursion kernel. Only N=1,...,L
can affect length L, because each marked insertion contains the length variable. -/
theorem inner_inversion (L p : ℕ) : coeff L (phi^p) =
    coeff L ((1+qMark)^p) + ∑ k ∈ range L, coeff L
      (((1/((k:ℚ)+1):ℚ)) • coeff k (derivative S (innerH p) * innerG^(k+1))) := by
  let _ : CharZero S := ⟨fun m n h => Nat.cast_injective (R := WalkWeights)
    (by simpa only [map_natCast] using congrArg (constantCoeff (R := WalkWeights)) h)⟩
  obtain ⟨U, h0, hu, hB⟩ := exists_burmann base
  let H := innerH p
  let V := H.subst U
  have V0 : coeff 0 V = (1+qMark)^p := by
    let ev := reexpand U h0
    have e : V = ev (innerH p) := rfl
    have ec (a:S) : ev (C a) = C a := by exact subst_C _
    have ex : ev X = U := subst_X (HasSubst.of_constantCoeff_zero h0)
    have eth : ev (innerH p) = C ((1+qMark)^p) * (1+C ((1-qMark)^2)*U)^p := by
      rw [innerH, map_mul ev, ec, map_pow ev, map_add ev, map_mul ev, map_one ev, ec, ex]
    rw [e, eth, coeff_zero_eq_constantCoeff_apply]
    simp [h0]
  have each (k : ℕ) : ((1/((k:ℚ)+1):ℚ)) • coeff k (derivative S H * innerG^(k+1)) =
      (X:S)^(k+1) * coeff (k+1) V := by
    have e : derivative S H * innerG^(k+1) =
        C ((X:S)^(k+1)) * (derivative S H * base^(k+1)) := by
      rw [innerG_base, mul_pow, map_pow]; ring
    rw [e, coeff_C_mul, ← hB H k, Algebra.smul_def]
    change (algebraMap ℚ S) _ * (_ * ((k+1:S)*coeff (k+1) V)) = _
    have hc : (algebraMap ℚ S) (1/((k:ℚ)+1)) * ((k:S)+1) = 1 := by
      have h := congrArg (algebraMap ℚ S) (div_mul_cancel₀ 1 (by positivity : (k:ℚ)+1 ≠ 0))
      simpa only [map_mul, map_add, map_natCast, map_one] using h
    linear_combination (X:S)^(k+1) * coeff (k+1) V * hc
  rw [← root_eval U h0 hu p, evalAt_innerX_coeff, sum_range_succ']
  change (∑ k ∈ range L, coeff (L-(k+1)) (coeff (k+1) V)) +
    coeff (L-0) (coeff 0 V) = _
  rw [V0, Nat.sub_zero, add_comm]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  rw [show innerH p=H by rfl, each, coeff_X_pow_mul', if_pos (by omega)]

end P09.WalkKernel
