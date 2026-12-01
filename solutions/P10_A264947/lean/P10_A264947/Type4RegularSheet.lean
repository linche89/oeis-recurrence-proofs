import P10_A264947.Type4HermitePoles
import P10_A264947.Type4Quartic
import P10_A264947.Type4HermiteAssembly

/-! A single admissible torus for the actual root coordinates, square root and
all the finite type-4 Hermite denominators. -/

namespace P10_A264947.Type4
open Grid Finset Admissible RowSpectrum Type4Chart

noncomputable def colorVandermondeDivisor : Laurent3 := colorVand weightVariables

private theorem colorVandermonde_value {w : Fin 4 → ℂ} (hw : ∏ i,w i=1) :
    value colorVandermondeDivisor w = colorVand w := by
  rw [← atWeights_apply w hw]
  simp only [colorVandermondeDivisor,colorVand,map_mul,map_sub,atWeights_variable]

theorem colorVandermondeDivisor_ne_zero : colorVandermondeDivisor ≠ 0 := by
  let w : Fin 4 → ℂ := ![1,2,4,1/8]
  have w0 : w 0=1 := rfl
  have w1 : w 1=2 := rfl
  have w2 : w 2=4 := rfl
  have w3 : w 3=1/8 := rfl
  have hw : ∏ i,w i=1 := by rw [Fin.prod_univ_four,w0,w1,w2,w3]; norm_num
  have he := colorVandermonde_value hw
  intro hz
  rw [hz] at he
  simp [value] at he
  unfold colorVand at he
  rw [w0,w1,w2,w3] at he
  norm_num at he

noncomputable abbrev spectralCoords (w : Fin 4 → ℂ) (u : ℂ) : Axis → ℂ :=
  coords (chartX w u) (chartY w u) (chartT u)

noncomputable abbrev spectralSquareRoot (w : Fin 4 → ℂ) (u : ℂ) : ℂ :=
  colorVand (fun i => w i/u)

structure RegularSheet (w : Fin 4 → ℂ) (u : ℂ) : Prop where
  root_ne_zero : u ≠ 0
  root_derivative : 4*u^3 - 2*e2 w*u - 2*e3 w ≠ 0
  distinct_colors : colorVand w ≠ 0
  square_root : (spectralSquareRoot w u)^2 = delta.eval (spectralCoords w u)
  square_root_ne_zero : spectralSquareRoot w u ≠ 0
  hermite : HermiteDomain (spectralCoords w u)

/-- The H denominator appearing in the spectral change of variables. -/
theorem RegularSheet.chartH {w : Fin 4 → ℂ} {u : ℂ} (h : RegularSheet w u) :
    2*(1+chartY w u+3*chartT u) ≠ 0 := h.hermite.amplitude

theorem RegularSheet.delta_ne_zero {w : Fin 4 → ℂ} {u : ℂ} (h : RegularSheet w u) :
    delta.eval (spectralCoords w u) ≠ 0 := h.square_root ▸ pow_ne_zero 2 h.square_root_ne_zero

/-- The selected radii work on every sheet at every angle. Further Laurent
divisors can still be included in the same choice. -/
theorem exists_regular_sheets_large (ps : Finset Laurent3) (hp : ∀ p∈ps,p≠0) :
    ∃ r : Fin 4 → ℝ, LargeRadii r ∧ (∀ i,0<r i) ∧ ∏ i,r i=1 ∧ Avoids r ps ∧
      TorusComponents.IsRegular (fun i => (r i:ℂ)) ∧
      (∀ (θ : Phase) (u : ℂ), let w := torusWeights (fun i => (r i:ℂ)) θ
        u^4=e2 w*u^2+2*e3 w*u+3 → RegularSheet w u) ∧
      ∀ n : ℕ,0<n → (a n:ℂ) = ∑ j,TorusComponents.component (fun i => (r i:ℂ)) j n := by
  classical
  obtain ⟨r,hlarge,hr,hm,ha,hreg,hd,hsum⟩ := exists_hermite_domain_large (insert colorVandermondeDivisor ps)
    (by intro p h; rcases mem_insert.mp h with rfl|h
        · exact colorVandermondeDivisor_ne_zero
        · exact hp _ h)
  refine ⟨r,hlarge,hr,hm,(fun p h => ha p (mem_insert_of_mem h)),hreg,?_,hsum⟩
  intro θ u w hu
  have hw : ∏ i,w i=1 := prod_torusWeights (fun i => (r i:ℂ)) (by exact_mod_cast hm) θ
  have hu0 : u ≠ 0 := by intro h; subst u; norm_num at hu
  have hV := ha _ (mem_insert_self ..) θ
  change value colorVandermondeDivisor w ≠ 0 at hV
  rw [colorVandermonde_value hw] at hV
  refine ⟨hu0, ?_, hV, chart_square_root w u hu0 hu (by simpa only [e4,Fin.prod_univ_four] using hw), ?_, ?_⟩
  · intro h
    apply hreg θ
    rw [← RegularSpectrum.bezout_root (e2 w) (e3 w) u hu,h,mul_zero]
  · intro h
    apply hV
    change colorVand (fun i => w i/u) = 0 at h
    rw [vand_normalize w u hu0,h,mul_zero]
  · simpa only [spectralCoords,chartY,chartT,one_div] using hd θ u hu (chartX w u)

/-- The denominators obtained from the torus supply exactly the hypotheses of
the Hermite assembly. -/
theorem HermiteDomain.toChartRegular {v : Axis → ℂ} (h : HermiteDomain v) : Hermite.ChartRegular v :=
  ⟨h.amplitude,h.pole,h.initial,h.reduced,h.primitive,h.terminal⟩

theorem RegularSheet.chartRegular {w : Fin 4 → ℂ} {u : ℂ} (h : RegularSheet w u) :
    Hermite.ChartRegular (spectralCoords w u) := h.hermite.toChartRegular

theorem exists_regular_sheets (ps : Finset Laurent3) (hp : ∀ p∈ps,p≠0) :
    ∃ r : Fin 4 → ℝ, (∀ i,0<r i) ∧ ∏ i,r i=1 ∧ Avoids r ps ∧
      TorusComponents.IsRegular (fun i => (r i:ℂ)) ∧
      (∀ (θ : Phase) (u : ℂ), let w := torusWeights (fun i => (r i:ℂ)) θ
        u^4=e2 w*u^2+2*e3 w*u+3 → RegularSheet w u) ∧
      ∀ n : ℕ,0<n → (a n:ℂ) = ∑ j,TorusComponents.component (fun i => (r i:ℂ)) j n := by
  obtain ⟨r,_,rest⟩ := exists_regular_sheets_large ps hp
  exact ⟨r,rest⟩

end P10_A264947.Type4

