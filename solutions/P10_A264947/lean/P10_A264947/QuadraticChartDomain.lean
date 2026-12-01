import P10_A264947.QuadraticChartEvaluation
import P10_A264947.QuadraticChartField

/-! Regularity on all sheets of a prescribed contour. The intersection of
the pointwise algebras remains stable under each coordinate derivative. -/
namespace P10_A264947.QuadraticChart
open QuadraticAlgebra Type4.RationalChart
noncomputable section

structure Domain (ι : Type*) (δ : F) where
  point : ι → Fin 3 → ℂ
  root : ι → ℂ
  value : ∀ p, HasValue (point p) δ ((root p)^2)
  root_ne : ∀ p, root p ≠ 0

variable {ι : Type*} {δ : F}

def Domain.algebra (G : Domain ι δ) : Subalgebra ℂ (Cover δ) :=
  ⨅ p, localAlgebra (G.point p) δ ⟨_,G.value p⟩

theorem Domain.mem (G : Domain ι δ) (f : Cover δ) :
    f ∈ G.algebra ↔ ∀ p, f.re ∈ regularAt (G.point p) ∧ f.im ∈ regularAt (G.point p) := by
  simp only [Domain.algebra,Algebra.mem_iInf]
  rfl

theorem Domain.embed_mem (G : Domain ι δ) (f : F) (hf : ∀ p, f ∈ regularAt (G.point p)) :
    algebraMap F (Cover δ) f ∈ G.algebra :=
  (G.mem _).mpr fun p => ⟨hf p,(regularAt _).zero_mem⟩

theorem Domain.root_mem (G : Domain ι δ) : (omega : Cover δ) ∈ G.algebra :=
  (G.mem _).mpr fun _ => ⟨(regularAt _).zero_mem,(regularAt _).one_mem⟩

theorem Domain.deriv_mem (G : Domain ι δ) (nz : δ ≠ 0) (j : Fin 3) (f : Cover δ)
    (h : f ∈ G.algebra) : liftDeriv δ nz (parameterDeriv j) f ∈ G.algebra := by
  apply (G.mem _).mpr
  intro p
  obtain ⟨hr,hi⟩ := (G.mem f).mp h p
  let S := regularAt (G.point p)
  have one : HasValue (G.point p) 1 1 := by simpa using HasValue.const (G.point p) 1
  have two : HasValue (G.point p) 2 2 := by simpa only [one_add_one_eq_two] using one.add one
  have denom := (two.mul (G.value p)).inv (mul_ne_zero (by norm_num) (pow_ne_zero 2 (G.root_ne p)))
  have der := regularAt_partial (show δ ∈ S from ⟨_,G.value p⟩) j
  refine ⟨regularAt_partial hr j, ?_⟩
  change parameterDeriv j f.im + parameterDeriv j δ/(2*δ)*f.im ∈ S
  rw [div_eq_mul_inv]
  exact S.add_mem (regularAt_partial hi j) (S.mul_mem (S.mul_mem der ⟨_,denom⟩) hi)

def Domain.partial (G : Domain ι δ) (nz : δ ≠ 0) (j : Fin 3) :
    Derivation ℂ G.algebra G.algebra where
  toFun f := ⟨liftDeriv δ nz (parameterDeriv j) f.val,G.deriv_mem nz j f.val f.property⟩
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' c x := Subtype.ext ((liftDeriv δ nz (parameterDeriv j)).map_smul c x.val)
  map_one_eq_zero' := Subtype.ext (liftDeriv δ nz (parameterDeriv j)).map_one_eq_zero
  leibniz' x y := Subtype.ext ((liftDeriv δ nz (parameterDeriv j)).leibniz x.val y.val)

def Domain.evaluation (G : Domain ι δ) (p : ι) : G.algebra →ₐ[ℂ] ℂ :=
  (sheetHom (G.point p) δ (G.root p) (G.value p)).comp
    (Subalgebra.inclusion (iInf_le _ p))

end
end P10_A264947.QuadraticChart
