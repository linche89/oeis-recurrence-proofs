import P10_A264947.Type211Chart
import P10_A264947.Type31Chart

/-! Identify the archived type-211 elliptic discriminant with the physical
color discriminant and its factor 16r⁶ in the original coordinates. -/
namespace P10_A264947.Type211
open Grid
open scoped Hermite

private def rawRow (l : List Mono) : Expr :=
  l.foldr (fun m p => .add (.mul (.mul (.const m.1) (.pow (.var .y) m.2.1))
    (.pow (.var .t) m.2.2)) p) (.const 0)
private def D : Expr :=
  let c i := rawRow (coefficientRow i)
  let x := Expr.var Axis.X
  c 0+x*(c 1+x*(c 2+x*(c 3+x*c 4)))

private def residual : Expr :=
  let x := Expr.var Axis.X
  let z := Expr.var Axis.y
  let r := Expr.var Axis.t
  let p := r+r^2+r^3+3*z
  let q := -(1+r)*(r^2+3*z)
  let I := 2*p^2-3*x*q*r+24*z*r^2
  let J := 288*p*z*r^2+18*x*p*q*r-27*q^2*r-108*x^2*z*r^3-8*p^3
  27*D-(8*I^3-J^2)

private theorem check : residual.tidy.normZero=true := by native_decide

private theorem rawRow_eval {R : Type*} [Field R] (x z r : R) (l : List Mono) :
    (rawRow l).eval (coords x z r) = val r z l := by
  induction l with
  | nil => simp [rawRow,val,Expr.eval]
  | cons a l ih =>
    change (a.1:R)*z^a.2.1*r^a.2.2+(rawRow l).eval (coords x z r) =
      (a.1:R)*z^a.2.1*r^a.2.2+val r z l
    rw [ih]

private theorem D_eval {R : Type*} [Field R] (x z r : R) :
    D.eval (coords x z r) = discriminant x r z := by
  simp only [D,Hermite.eval_add,Expr.eval,rawRow_eval,coords,discriminant,
    quartic,discCoeff,chartAt]

theorem color_discriminant {R : Type*} [Field R] [CharZero R] (x r z : R) (hr : r≠0) :
    discriminant x r z = 16*r^6*Type31.colorDisc x (chartE r z) (chartF r z) z := by
  let p := r+r^2+r^3+3*z
  let q := -(1+r)*(r^2+3*z)
  let I := 2*p^2-3*x*q*r+24*z*r^2
  let J := 288*p*z*r^2+18*x*p*q*r-27*q^2*r-108*x^2*z*r^3-8*p^3
  have h := Expr.normZero_sound _ check (coords x z r)
  rw [Expr.eval_tidy] at h
  simp only [residual,Hermite.eval_sub,Hermite.eval_pow,Expr.eval,D_eval,coords] at h
  norm_num at h
  have hc : 27*discriminant x r z-(8*I^3-J^2)=0 := by
    dsimp only [p,q,I,J]
    linear_combination h
  have ep : chartE r z = p/r := by unfold chartE p; field_simp [hr]
  have fq : chartF r z = q/(2*r) := by unfold chartF q; field_simp [hr]
  calc
    _ = (8*I^3-J^2)/27 := by
      apply (eq_div_iff (by norm_num : (27:R)≠0)).mpr
      linear_combination hc
    _ = _ := by
      rw [ep,fq,Type31.colorDisc]
      dsimp only [I,J]
      field_simp [hr]
      ring

end P10_A264947.Type211
