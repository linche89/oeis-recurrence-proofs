import P10_A264947.Type4Quartic

/-! Rational coordinates on the marked spectral root cover. If u is the
marked root, the four parameters hᵢ = wᵢ/(u+wᵢ) add up to one. Thus the
normalized weights, the chart variables and the signed square root are
rational functions of three independent parameters. -/
namespace P10_A264947.Type4
open RowSpectrum Type4Chart Finset

variable {F : Type*} [Field F]

def markedParameters (w : Fin 4 → F) (u : F) (i : Fin 4) : F := w i / (u+w i)

def simplex (q : Fin 3 → F) : Fin 4 → F := Fin.snoc q (1-∑ i, q i)

def normalizedColors (q : Fin 3 → F) (i : Fin 4) :=
  simplex q i / (1-simplex q i)

private theorem colors_injective (w : Fin 4 → F) (hv : colorVand w ≠ 0) : Function.Injective w := by
  simp only [colorVand,mul_ne_zero_iff,sub_ne_zero] at hv
  intro i j he
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; grind)

/-- Substituting −wᵢ into the characteristic polynomial gives its nonzero
value as the product of the three differences and the marked color. -/
theorem root_add_color_ne (w : Fin 4 → F) (u : F) (hw : ∀ i, w i≠0)
    (hv : colorVand w ≠ 0) (hr : u^4=e2 w*u^2+2*e3 w*u+3*e4 w) (i : Fin 4) :
    u+w i ≠ 0 := by
  classical
  intro h
  have hu : u = -w i := eq_neg_of_add_eq_zero_left h
  have hi := colors_injective w hv
  have E : (-w i)^4-e2 w*(-w i)^2-2*e3 w*(-w i)-3*e4 w =
      -w i * ∏ j : Fin 4, (if j=i then 1 else w j-w i) := by
    fin_cases i <;> simp [e2,e3,e4,Fin.prod_univ_four] <;> ring
  have nz : -w i * ∏ j : Fin 4, (if j=i then 1 else w j-w i) ≠ 0 := by
    apply mul_ne_zero (neg_ne_zero.mpr (hw i))
    apply prod_ne_zero_iff.mpr
    intro j _
    by_cases hji : j=i
    · simp [hji]
    · simp [hji,sub_ne_zero.mpr (hi.ne hji)]
  apply nz
  rw [← E, ← hu]
  linear_combination hr

theorem marked_sum (w : Fin 4 → F) (u : F)
    (hd : ∀ i, u+w i≠0) (hr : u^4=e2 w*u^2+2*e3 w*u+3*e4 w) :
    ∑ i, markedParameters w u i = 1 := by
  simp only [Fin.sum_univ_four, markedParameters]
  field_simp [hd 0, hd 1, hd 2, hd 3]
  simp only [e2,e3,e4] at hr
  linear_combination -hr

/-- Three marked parameters recover all four actual normalized weights. -/
theorem recover_normalized (w : Fin 4 → F) (u : F) (hu : u≠0)
    (hd : ∀ i, u+w i≠0) (hr : u^4=e2 w*u^2+2*e3 w*u+3*e4 w) :
    let q := fun i : Fin 3 => markedParameters w u i.castSucc
    (∀ i, 1-simplex q i ≠ 0) ∧ normalizedColors q = fun i => w i/u := by
  let q := fun i : Fin 3 => markedParameters w u i.castSucc
  have eq : simplex q = markedParameters w u := by
    funext i
    refine Fin.lastCases ?_ (fun j => by simp [simplex,q]) i
    have h := marked_sum w u hd hr
    rw [Fin.sum_univ_castSucc] at h
    simp only [simplex, Fin.snoc_last]
    dsimp only [q]
    linear_combination -h
  have den (i : Fin 4) : 1-simplex q i = u/(u+w i) := by
    rw [eq,markedParameters]
    field_simp [hd i]
    ring
  refine ⟨fun i => den i ▸ div_ne_zero hu (hd i),?_⟩
  funext i
  change simplex q i/(1-simplex q i)=w i/u
  rw [den,eq,markedParameters]
  field_simp [hu,hd i]

end P10_A264947.Type4
