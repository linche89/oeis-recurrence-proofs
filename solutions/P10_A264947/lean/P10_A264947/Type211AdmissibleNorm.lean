import P10_A264947.PolynomialGrid
import P10_A264947.AdmissibleTorus
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

namespace P10_A264947.Type211.Admissible
open Finset Grid MvPolynomial RowSpectrum

abbrev RootPoly := MvPolynomial (Fin 4) ℂ

noncomputable section

/-- On a product-minus-three spectrum this polynomial is the inverse of
the marked root. It is defined even before imposing the product condition. -/
def inverseRoot {R : Type*} [CommRing R] [Algebra ℂ R] (l : Fin 4 → R) (i : Fin 4) : R :=
  algebraMap ℂ R (-1/3) * ∏ k, if k=i then 1 else l k

inductive PairKind | orbit211 | orbit31

variable (kind : PairKind)

def pairChart {R : Type*} [CommRing R] [Algebra ℂ R] (l : Fin 4 → R) (i j : Fin 4) : Axis → R :=
  match kind with
  | .orbit211 => coords 0 (inverseRoot l i ^ 4) (algebraMap ℂ R (-1/3) * l j * inverseRoot l i)
  | .orbit31 => coords 0 (l j*inverseRoot l i) (inverseRoot l i^3*inverseRoot l j)

/-- The twelve factors run over ordered distinct roots. The diagonal is the
collision locus of the two marked roots. -/
def pairNorm {R : Type*} [CommRing R] [Algebra ℂ R] (e : Expr) (l : Fin 4 → R) : R :=
  ∏ i, ∏ j, if i=j then 1 else e.eval (pairChart kind l i j)

private theorem inverseRoot_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (l : Fin 4 → R) (i : Fin 4) :
    f (inverseRoot l i) = inverseRoot (fun k => f (l k)) i := by
  simp [inverseRoot,map_prod,apply_ite]

theorem pairNorm_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (e : Expr) (l : Fin 4 → R) :
    f (pairNorm kind e l) = pairNorm kind e (fun i => f (l i)) := by
  simp only [pairNorm,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  split_ifs with h
  · exact map_one f
  · rw [show f (e.eval (pairChart kind l i j)) = _ from Expr.map_eval f.toRingHom (pairChart kind l i j) e]
    congr 1
    funext k
    cases kind <;> cases k <;> simp [pairChart,coords,inverseRoot_map]

private theorem inverseRoot_perm {R : Type*} [CommRing R] [Algebra ℂ R] (s : Equiv.Perm (Fin 4))
    (l : Fin 4 → R) (i : Fin 4) : inverseRoot (l ∘ s) i = inverseRoot l (s i) := by
  unfold inverseRoot
  congr 1
  apply Fintype.prod_equiv s
  intro k
  simp [Function.comp_apply]

theorem pairNorm_perm {R : Type*} [CommRing R] [Algebra ℂ R] (s : Equiv.Perm (Fin 4))
    (e : Expr) (l : Fin 4 → R) : pairNorm kind e (l ∘ s) = pairNorm kind e l := by
  apply Fintype.prod_equiv s
  intro i
  apply Fintype.prod_equiv s
  intro j
  cases kind <;> simp [pairChart,inverseRoot_perm,Function.comp_apply]

def symmetricNorm (e : Expr) : RootPoly := pairNorm kind e X

theorem symmetricNorm_symmetric (e : Expr) : (symmetricNorm kind e).IsSymmetric := by
  intro s
  rw [symmetricNorm,pairNorm_map]
  simpa [Function.comp_def] using pairNorm_perm kind s e (X : Fin 4 → RootPoly)

/-- Express the ordered-pair product in elementary symmetric functions of
the four roots. Existence in the base ring is all the avoidance argument uses. -/
def descendedNorm (e : Expr) : RootPoly :=
  (esymmAlgEquiv (Fin 4) ℂ (Fintype.card_fin 4)).symm ⟨symmetricNorm kind e,symmetricNorm_symmetric kind e⟩

theorem descendedNorm_value (e : Expr) (l : Fin 4 → ℂ) :
    aeval (fun i : Fin 4 => aeval l (esymm (Fin 4) ℂ (i.val+1))) (descendedNorm kind e) = pairNorm kind e l := by
  have h := (esymmAlgEquiv (Fin 4) ℂ (Fintype.card_fin 4)).apply_symm_apply
    (⟨symmetricNorm kind e,symmetricNorm_symmetric kind e⟩ : symmetricSubalgebra (Fin 4) ℂ)
  change esymmAlgHom (Fin 4) ℂ 4 (descendedNorm kind e) = _ at h
  have hv := congrArg (fun s : symmetricSubalgebra (Fin 4) ℂ => aeval l (s.val)) h
  simp only [esymmAlgHom_apply,MvPolynomial.comp_aeval_apply] at hv
  exact hv.trans (by simp [symmetricNorm,pairNorm_map])

theorem inverseRoot_eq (l : Fin 4 → ℂ) (hp : ∏ i,l i = -3) (i : Fin 4) :
    inverseRoot l i = (l i)⁻¹ := by
  have hn : l i ≠ 0 := by intro hz; have h := prod_eq_zero (mem_univ i) hz; rw [hp] at h; norm_num at h
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel₀ hn]
  have hprod : l i*(∏ k, if k=i then 1 else l k) = ∏ k,l k := by
    fin_cases i <;> simp +decide [Fin.prod_univ_four] <;> ring
  unfold inverseRoot
  simp only [Algebra.algebraMap_self_apply]
  linear_combination -(hprod.trans hp)/3

theorem pairChart_value (l : Fin 4 → ℂ) (hp : ∏ i,l i = -3) (i j : Fin 4) :
    pairChart kind l i j = match kind with
    | .orbit211 => coords 0 (1/(l i)^4) (-(l j/l i)/3)
    | .orbit31 => coords 0 (l j/l i) (1/(l i^3*l j)) := by
  cases kind <;> simp only [pairChart,inverseRoot_eq l hp]
  all_goals congr 1 <;> simp [div_eq_mul_inv] <;> ring

end
end P10_A264947.Type211.Admissible
