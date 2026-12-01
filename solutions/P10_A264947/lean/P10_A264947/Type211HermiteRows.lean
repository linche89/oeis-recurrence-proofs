import P10_A264947.Type211HermiteInitial

/-! The nine Hermite derivatives in the original type-211 certificate.
Clear only the least common scalar denominator in each row. Each multiplier,
and a cofactor excluding any new pole, is checked alongside the residual. -/
namespace P10_A264947.Type211.Hermite
open Grid Connection

private def rows := formData
  (type211_forms% "f0 b0 f1 b1 f2 b2 f3 b3 f4 b4 f5 b5 f6 b6 f7 b7 f8 b8 f9 --weights")

def reducedForm (k : ℕ) : Form :=
  if k=0 then fzero else readForm rows (2*k) 1

def reductionPrimitive (k : ℕ) : Form := readForm rows (2*k+1) 1

theorem reducedForm_pole (k : ℕ) : (reducedForm k).pole=1 := by
  by_cases hk : k=0 <;> simp [reducedForm,hk,fzero,readForm]

private def scalar (k j : ℕ) := readScalar rows[76+5*k+j]!

private def tDen (f : Form) := f.den^2*scale 1
private def zDen (f : Form) := f.den*scale 0

def stepChecks (k : ℕ) : Bool :=
  let f := reducedForm k
  let n := reducedForm (k+1)
  let b := reductionPrimitive k
  let q := scalar k
  [q 1*tNum f - q 2*n.pack*poleProduct - q 3*zNum b,
   q 1*tDen f-q 0, q 2*n.den-q 0, q 3*zDen b-q 0,
   tDen f*n.den*zDen b - q 0*q 4].all (fun e => e.tidy.normZero)

private theorem zero_checked {R : Type*} [CommRing R] (p : Expr) (hp : p.tidy.normZero=true)
    (v : Axis → R) : p.eval v = 0 := by
  simpa only [Expr.eval_tidy] using Expr.normZero_sound _ hp v

theorem step_of_checks {R : Type*} [Field R] (v : Axis → R) (k : ℕ)
    (h : stepChecks k = true) (hwz : (scale 0).eval v ≠ 0) (hwt : (scale 1).eval v ≠ 0)
    (hG : poleProduct.eval v ≠ 0) (hf : (reducedForm k).den.eval v ≠ 0)
    (hn : (reducedForm (k+1)).den.eval v ≠ 0) (hb : (reductionPrimitive k).den.eval v ≠ 0) :
    tCovariant v (reducedForm k) =
      (reducedForm (k+1)).value v + zCovariant v (reductionPrimitive k) := by
  let f := reducedForm k
  let n := reducedForm (k+1)
  let b := reductionPrimitive k
  let q := scalar k
  change [q 1*tNum f - q 2*n.pack*poleProduct - q 3*zNum b,
    q 1*tDen f-q 0, q 2*n.den-q 0, q 3*zDen b-q 0,
    tDen f*n.den*zDen b - q 0*q 4].all (fun e => e.tidy.normZero) = true at h
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at h
  obtain ⟨hr,ht,hnw,hz,hc⟩ := h
  replace hr := zero_checked _ hr v
  replace ht := zero_checked _ ht v
  replace hnw := zero_checked _ hnw v
  replace hz := zero_checked _ hz v
  replace hc := zero_checked _ hc v
  simp only [eval_sub,eval_mul,sub_eq_zero] at ht hnw hz hc
  simp only [eval_sub,eval_mul] at hr
  have ht0 : (tDen f).eval v≠0 := mul_ne_zero (pow_ne_zero _ hf) hwt
  have hz0 : (zDen b).eval v≠0 := mul_ne_zero hb hwz
  have hq : (q 0).eval v≠0 := by
    intro e
    rw [e,zero_mul] at hc
    exact mul_ne_zero (mul_ne_zero ht0 hn) hz0 hc
  change (tNum f).eval v / ((tDen f).eval v * poleProduct.eval v^(f.pole+1)) =
    n.pack.eval v / (n.den.eval v * poleProduct.eval v^n.pole) +
    (zNum b).eval v / ((zDen b).eval v * poleProduct.eval v^(b.pole+1))
  rw [show f.pole=1 from reducedForm_pole _,show n.pole=1 from reducedForm_pole _,
    show b.pole=1 from rfl,pow_one]
  let G := poleProduct.eval v
  have h1 : (tNum f).eval v / ((tDen f).eval v * G^2) =
      (q 1).eval v*(tNum f).eval v / ((q 0).eval v*G^2) := by
    field_simp [hq,ht0,hG,G]; linear_combination -(tNum f).eval v * ht
  have h2 : n.pack.eval v / (n.den.eval v * G) =
      (q 2).eval v*n.pack.eval v*G / ((q 0).eval v*G^2) := by
    apply (div_eq_div_iff (mul_ne_zero hn hG) (mul_ne_zero hq (pow_ne_zero _ hG))).mpr
    linear_combination -n.pack.eval v * G^2 * hnw
  have h3 : (zNum b).eval v / ((zDen b).eval v * G^2) =
      (q 3).eval v*(zNum b).eval v / ((q 0).eval v*G^2) := by
    field_simp [hq,hz0,hG,G]; linear_combination -(zNum b).eval v * hz
  rw [h1,h2,h3,← add_div]
  congr 1
  linear_combination hr

end P10_A264947.Type211.Hermite
