import P10_A264947.EllipticConnection
import P10_A264947.Type211Hermite

/-! Integer numerator identities of Hermite forms on a three-dimensional
elliptic basis. The pole polynomial and both connections belong to the chart. -/
namespace P10_A264947.Elliptic.Connection
open Grid Type211.Hermite

def value {R : Type*} [Field R] (m : Connection) (f : Form) (v : Axis → R) :=
  f.pack.eval v / (f.den.eval v*m.pole.eval v^f.pole)

def matRow (m : Connection) (a : Fin 2) (f : Form) :=
  f.coeffs 0*m.numerator a 0+f.coeffs 1*m.numerator a 1+f.coeffs 2*m.numerator a 2

def transverseNum (m : Connection) (f : Form) :=
  m.scale 0*(f.pack.differentiate .y*m.pole - .const f.pole*f.pack*m.pole.differentiate .y) +
    m.matRow 0 f
def transverseDen (m : Connection) (f : Form) := f.den*m.scale 0

def ordinaryNum (m : Connection) (f : Form) :=
  let N := f.pack
  let d := f.den
  m.scale 1*((N.differentiate .t*d-N*d.differentiate .t)*m.pole -
    .const f.pole*N*d*m.pole.differentiate .t) + d*m.matRow 1 f
def ordinaryDen (m : Connection) (f : Form) := f.den^2*m.scale 1

def transverse {R : Type*} [Field R] (m : Connection) (f : Form) (v : Axis → R) :=
  (m.transverseNum f).eval v / ((m.transverseDen f).eval v*m.pole.eval v^(f.pole+1))
def ordinary {R : Type*} [Field R] (m : Connection) (f : Form) (v : Axis → R) :=
  (m.ordinaryNum f).eval v / ((m.ordinaryDen f).eval v*m.pole.eval v^(f.pole+1))

def stepCheck (m : Connection) (f n b : Form) (q : ℕ → Expr) : Bool :=
  [q 1*m.ordinaryNum f-q 2*n.pack*m.pole-q 3*m.transverseNum b,
   q 1*m.ordinaryDen f-q 0,q 2*n.den-q 0,q 3*m.transverseDen b-q 0,
   m.ordinaryDen f*n.den*m.transverseDen b-q 0*q 4].all (fun e => e.tidy.normZero)

theorem checked_zero {R : Type*} [CommRing R] (p : Expr) (h : p.tidy.normZero=true)
    (v : Axis → R) : p.eval v = 0 := by
  simpa only [Expr.eval_tidy] using Expr.normZero_sound _ h v

theorem step {R : Type*} [Field R] (m : Connection) (v : Axis → R) (f n b : Form) (q : ℕ → Expr)
    (h : m.stepCheck f n b q = true) (pf : f.pole=1) (pn : n.pole=1) (pb : b.pole=1)
    (hy : (m.scale 0).eval v≠0) (ht : (m.scale 1).eval v≠0) (hG : m.pole.eval v≠0)
    (hf : f.den.eval v≠0) (hn : n.den.eval v≠0) (hb : b.den.eval v≠0) :
    m.ordinary f v=m.value n v + m.transverse b v := by
  simp only [stepCheck,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at h
  obtain ⟨hr,hu,hv,hw,hl⟩ := h
  replace hr := checked_zero _ hr v
  replace hu := checked_zero _ hu v
  replace hv := checked_zero _ hv v
  replace hw := checked_zero _ hw v
  replace hl := checked_zero _ hl v
  simp only [eval_sub,eval_mul,sub_eq_zero] at hu hv hw hl
  simp only [eval_sub,eval_mul] at hr
  have ht0 : (m.ordinaryDen f).eval v≠0 := mul_ne_zero (pow_ne_zero _ hf) ht
  have hz0 : (m.transverseDen b).eval v≠0 := mul_ne_zero hb hy
  have hq : (q 0).eval v≠0 := by
    intro e
    rw [e,zero_mul] at hl
    exact mul_ne_zero (mul_ne_zero ht0 hn) hz0 hl
  rw [ordinary,value,transverse,pf,pn,pb,pow_one]
  let G := m.pole.eval v
  have h1 : (m.ordinaryNum f).eval v/((m.ordinaryDen f).eval v*G^2) =
      (q 1).eval v*(m.ordinaryNum f).eval v/((q 0).eval v*G^2) := by
    field_simp [hq,ht0,hG,G]; linear_combination -(m.ordinaryNum f).eval v*hu
  have h2 : n.pack.eval v/(n.den.eval v*G) =
      (q 2).eval v*n.pack.eval v*G/((q 0).eval v*G^2) := by
    apply (div_eq_div_iff (mul_ne_zero hn hG) (mul_ne_zero hq (pow_ne_zero _ hG))).mpr
    linear_combination -n.pack.eval v*G^2*hv
  have h3 : (m.transverseNum b).eval v/((m.transverseDen b).eval v*G^2) =
      (q 3).eval v*(m.transverseNum b).eval v/((q 0).eval v*G^2) := by
    field_simp [hq,hz0,hG,G]; linear_combination -(m.transverseNum b).eval v*hw
  rw [h1,h2,h3,← add_div]
  congr 1
  linear_combination hr

end P10_A264947.Elliptic.Connection
