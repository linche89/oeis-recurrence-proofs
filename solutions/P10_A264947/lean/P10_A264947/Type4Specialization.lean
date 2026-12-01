import P10_A264947.RationalEvaluation
import P10_A264947.RationalCoordinates
import P10_A264947.Type4RegularSheet
import P10_A264947.Type4ChartAlgebra

namespace P10_A264947.Type4.RationalChart
open Finset Grid RowSpectrum Type4Chart Hermite
noncomputable section

def sheetPoint (w : Fin 4 → ℂ) (u : ℂ) : Fin 3 → ℂ :=
  fun i => markedParameters w u i.castSucc

private theorem one_value (q : Fin 3 → ℂ) : HasValue q 1 1 := by simpa using HasValue.const q 1

theorem HasValue.pow {q : Fin 3 → ℂ} {f : F} {x : ℂ} (hf : HasValue q f x) (n : ℕ) :
    HasValue q (f^n) (x^n) := by
  induction n with
  | zero => simpa using one_value q
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem expr_value (q : Fin 3 → ℂ) (v : Axis → F) (c : Axis → ℂ)
    (hv : ∀ i, HasValue q (v i) (c i)) (a : Expr) : HasValue q (a.eval v) (a.eval c) := by
  induction a with
  | const d => simpa only [Expr.eval,map_intCast] using HasValue.const q (d:ℂ)
  | var i => exact hv i
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | neg _ h => exact h.neg
  | pow p n h => exact h.pow n

private theorem simplex_value (q : Fin 3 → ℂ) (i : Fin 4) :
    HasValue q (simplex param i) (simplex q i) := by
  refine Fin.lastCases ?_ (fun j => by simpa [simplex] using param_value q j) i
  simp only [simplex,Fin.snoc_last,Fin.sum_univ_three]
  exact (one_value q).sub (((param_value q 0).add (param_value q 1)).add (param_value q 2))

theorem colors_value (w : Fin 4 → ℂ) (u : ℂ) (hprod : e4 w=1)
    (hr : u^4=e2 w*u^2+2*e3 w*u+3) (hs : RegularSheet w u) (i : Fin 4) :
    HasValue (sheetPoint w u) (genericColors i) (w i/u) := by
  have hw (j : Fin 4) : w j ≠ 0 := by
    intro h
    have heq : ∏ i, w i = 1 := by simpa only [e4,Fin.prod_univ_four] using hprod
    exact one_ne_zero (heq.symm.trans (prod_eq_zero (mem_univ j) h))
  have hr' : u^4=e2 w*u^2+2*e3 w*u+3*e4 w := by simpa [hprod] using hr
  have hd := root_add_color_ne w u hw hs.distinct_colors hr'
  obtain ⟨hd',hcolors⟩ := recover_normalized w u hs.root_ne_zero hd hr'
  let q := sheetPoint w u
  have val := simplex_value q i
  have h := val.div ((one_value q).sub val) (hd' i)
  exact (congrFun hcolors i) ▸ h

theorem chart_values (w : Fin 4 → ℂ) (u : ℂ) (hprod : e4 w=1)
    (hr : u^4=e2 w*u^2+2*e3 w*u+3) (hs : RegularSheet w u) :
    (∀ a, HasValue (sheetPoint w u) (genericCoords a) (spectralCoords w u a)) ∧
    HasValue (sheetPoint w u) genericRoot (spectralSquareRoot w u) := by
  let q := sheetPoint w u
  let z := fun i => w i/u
  have hc (i : Fin 4) : HasValue q (genericColors i) (z i) := colors_value w u hprod hr hs i
  have h1 : HasValue q (e1 genericColors) (e1 z) :=
    (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  have h3 : HasValue q (e3 genericColors) (e3 z) := by
    unfold e3
    repeat' first | exact hc _ | apply HasValue.add | apply HasValue.mul
  have h4 : HasValue q (e4 genericColors) (e4 z) := (((hc 0).mul (hc 1)).mul (hc 2)).mul (hc 3)
  have eone : e1 z = chartX w u := by
    change w 0/u+w 1/u+w 2/u+w 3/u = (w 0+w 1+w 2+w 3)/u
    ring
  have ethree : e3 z = chartY w u := by
    simp only [chartY,e3,z]
    field_simp [hs.root_ne_zero]
  have efour : e4 z = chartT u := by
    change (w 0/u)*(w 1/u)*(w 2/u)*(w 3/u) = 1/u^4
    rw [← hprod]
    unfold e4
    ring
  refine ⟨?_,?_⟩
  · intro a
    cases a with
    | X => rw [eone] at h1; exact h1
    | y => rw [ethree] at h3; exact h3
    | t => rw [efour] at h4; exact h4
  · change HasValue q (colorVand genericColors) (colorVand z)
    unfold colorVand
    repeat' first | exact hc _ | apply HasValue.mul | apply HasValue.sub

/-- The subalgebra containing both exact primitives consists entirely of
functions regular at every point of the chosen spectral torus. -/
theorem chart_regular_at (w : Fin 4 → ℂ) (u : ℂ) (hprod : e4 w=1)
    (hr : u^4=e2 w*u^2+2*e3 w*u+3) (hs : RegularSheet w u) :
    chartAlgebra ℂ genericCoords genericRoot ≤ regularAt (sheetPoint w u) := by
  obtain ⟨coord,sqrt⟩ := chart_values w u hprod hr hs
  apply Algebra.adjoin_le
  rintro _ ⟨g,rfl⟩
  cases g with
  | x => exact ⟨_,coord .X⟩
  | y => exact ⟨_,coord .y⟩
  | t => exact ⟨_,coord .t⟩
  | root => exact ⟨_,sqrt⟩
  | rootInv => exact ⟨_,sqrt.inv hs.square_root_ne_zero⟩
  | poleInv p =>
    have value := expr_value _ _ _ coord (poleExpr p)
    exact ⟨_,value.inv (pole_value_ne _ hs.chartRegular hs.hermite.parameter
      (isUnit_iff_ne_zero.mp hs.hermite.compression) p)⟩

theorem ambient_regular (w : Fin 4 → ℂ) (u : ℂ) (hprod : e4 w=1)
    (hr : u^4=e2 w*u^2+2*e3 w*u+3) (hs : RegularSheet w u) :
    ChartRegular genericCoords ∧ EulerAction.val (genericCoords .t) denominator ≠ 0 := by
  obtain ⟨coord,_⟩ := chart_values w u hprod hr hs
  have poles (p : PoleIndex) : (poleExpr p).eval genericCoords ≠ 0 :=
    (expr_value _ _ _ coord _).ne_zero (pole_value_ne _ hs.chartRegular hs.hermite.parameter
      (isUnit_iff_ne_zero.mp hs.hermite.compression) p)
  refine ⟨⟨?_,poles .connectionPole,poles .initial,fun i => poles (.reduced i),
    fun i => poles (.primitive i),poles .terminal⟩,?_⟩
  · simpa only [amplitude_pole_value] using poles .amplitude
  · simpa only [compression_pole_value] using poles .compression

end
end P10_A264947.Type4.RationalChart
