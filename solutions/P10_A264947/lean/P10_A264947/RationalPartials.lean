import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! Coordinate derivations on the rational function field of the three free
marked parameters h₀,h₁,h₂. Extend the polynomial derivations through the
localization using the base-change theorem for Kähler differentials. -/
namespace P10_A264947.Type4.RationalChart
open scoped nonZeroDivisors

section Extension
variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
variable [Algebra.FormallyEtale A B]

noncomputable def extend (D : Derivation k A A) : Derivation k B B :=
  let f := ((Algebra.linearMap A B).comp D.liftKaehlerDifferential).liftBaseChange B
  (f.comp (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A B).symm.toLinearMap).compDer
    (KaehlerDifferential.D k B)

theorem extend_algebraMap (D : Derivation k A A) (a : A) :
    extend D (algebraMap A B a) = algebraMap A B (D a) := by
  change (((Algebra.linearMap A B).comp D.liftKaehlerDifferential).liftBaseChange B)
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A B).symm
      (KaehlerDifferential.D k B (algebraMap A B a))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_one_tmul, LinearMap.comp_apply, D.liftKaehlerDifferential_comp_D]
  rfl
end Extension

abbrev R := MvPolynomial (Fin 3) ℂ
abbrev F := FractionRing R

local instance : Algebra.FormallyEtale R F :=
  Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors R)

noncomputable def param (i : Fin 3) : F := algebraMap R F (MvPolynomial.X i)
noncomputable def parameterDeriv (i : Fin 3) : Derivation ℂ F F := extend (MvPolynomial.pderiv i)

theorem partial_param (i j : Fin 3) : parameterDeriv i (param j) = if j=i then 1 else 0 := by
  unfold parameterDeriv param
  rw [extend_algebraMap]
  by_cases h : j=i <;> simp [h]

/-- A derivation on the rational function field is determined by its values
on the three free parameters. -/
theorem derivation_ext {D E : Derivation ℂ F F} (h : ∀ i, D (param i)=E (param i)) : D=E := by
  have poly (p : R) : D (algebraMap R F p) = E (algebraMap R F p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      change D (algebraMap R F (algebraMap ℂ R c))=E (algebraMap R F (algebraMap ℂ R c))
      rw [← IsScalarTower.algebraMap_apply, D.map_algebraMap, E.map_algebraMap]
    | add a b ha hb => simp only [map_add,ha,hb]
    | mul_X a i ha =>
      have hi : D (algebraMap R F (MvPolynomial.X i)) = E (algebraMap R F (MvPolynomial.X i)) := h i
      simp only [map_mul, Derivation.leibniz, ha, hi]
  ext x
  obtain ⟨⟨a,b⟩,hb⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hr := congrArg D hb
  have hs := congrArg E hb
  simp only [Derivation.leibniz,smul_eq_mul] at hr hs
  have hn : algebraMap R F b.val ≠ 0 := (IsLocalization.map_units F b).ne_zero
  apply mul_left_cancel₀ hn
  rw [poly b.val, poly a] at hr
  linear_combination hr-hs

theorem partial_commute (i j : Fin 3) : Function.Commute (parameterDeriv i) (parameterDeriv j) := by
  have e : ⁅parameterDeriv i,parameterDeriv j⁆ = 0 := by
    apply derivation_ext
    intro k
    rw [Derivation.commutator_apply,partial_param,partial_param]
    split_ifs <;> simp
  intro f
  exact sub_eq_zero.mp (show parameterDeriv i (parameterDeriv j f)-parameterDeriv j (parameterDeriv i f)=0 from
    congrArg (fun D : Derivation ℂ F F => D f) e)

end P10_A264947.Type4.RationalChart
