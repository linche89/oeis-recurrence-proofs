import P10_A264947.RationalPartials
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Commuting coordinate derivatives on a cover with signed root s² = Δ. -/
namespace P10_A264947.QuadraticChart
open QuadraticAlgebra

variable {K B : Type*} [Field K] [Field B] [CharZero B] [Algebra K B]
abbrev Cover (δ : B) := QuadraticAlgebra B δ 0

private def liftFn (δ : B) (D : Derivation K B B) (f : Cover δ) : Cover δ :=
  ⟨D f.re, D f.im + D δ/(2*δ)*f.im⟩

noncomputable def liftDeriv (δ : B) (nz : δ ≠ 0) (D : Derivation K B B) :
    Derivation K (Cover δ) (Cover δ) where
  toFun := liftFn δ D
  map_add' x y := by ext <;> simp [liftFn] <;> ring
  map_smul' c x := by
    apply QuadraticAlgebra.ext
    · exact D.map_smul c x.re
    · change D (c • x.im) + D δ/(2*δ)*(c • x.im)=c • (D x.im+D δ/(2*δ)*x.im)
      rw [D.map_smul]
      simp only [Algebra.smul_def]
      ring
  map_one_eq_zero' := by
    ext <;> simp [liftFn,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  leibniz' x y := by
    change liftFn δ D (x*y) = x*liftFn δ D y + y*liftFn δ D x
    ext <;> simp [liftFn,Derivation.leibniz,smul_eq_mul]
    · field_simp [nz]
      ring
    · ring

theorem liftDeriv_embed (δ : B) (nz : δ ≠ 0) (D : Derivation K B B) (b : B) :
    liftDeriv δ nz D (algebraMap B (Cover δ) b) = algebraMap B (Cover δ) (D b) := by
  ext <;> simp [liftDeriv,liftFn,algebraMap_eq]

theorem liftDeriv_commute (δ : B) (nz : δ ≠ 0) (D E : Derivation K B B)
    (comm : Function.Commute D E) : Function.Commute (liftDeriv δ nz D) (liftDeriv δ nz E) := by
  have mixed : D (E δ/(2*δ)) = E (D δ/(2*δ)) := by
    have hD : D 2=0 := D.map_natCast 2
    have hE : E 2=0 := E.map_natCast 2
    simp only [Derivation.leibniz_div,Derivation.leibniz,hD,hE,smul_eq_mul,mul_zero,add_zero,comm δ]
    ring
  intro f
  apply QuadraticAlgebra.ext
  · exact comm f.re
  · change D (E f.im + E δ/(2*δ)*f.im) + D δ/(2*δ)*(E f.im+E δ/(2*δ)*f.im) =
        E (D f.im + D δ/(2*δ)*f.im) + E δ/(2*δ)*(D f.im+D δ/(2*δ)*f.im)
    simp only [map_add,Derivation.leibniz,smul_eq_mul,mixed,comm f.im]
    ring

end P10_A264947.QuadraticChart
