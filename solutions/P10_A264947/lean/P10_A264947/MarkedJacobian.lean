import P10_A264947.Type4RootParameters
import P10_A264947.CoordinateFrame

/-! Jacobian of the three symmetric coordinates with respect to the three
independent marked parameters. Its determinant is a Vandermonde times the
product of the four regular factors 1+zᵢ on the marked hyperplane. -/
namespace P10_A264947.Type4
open RowSpectrum Type4Chart Matrix Finset CoordinateFrame

variable {F : Type*} [CommRing F]

def colorCoordinates (z : Fin 4 → F) : Fin 3 → F := ![e1 z, e3 z, e4 z]

private def colorGradient (z : Fin 4 → F) : Matrix (Fin 4) (Fin 3) F :=
  !![1, z 1*z 2+z 1*z 3+z 2*z 3, z 1*z 2*z 3;
     1, z 0*z 2+z 0*z 3+z 2*z 3, z 0*z 2*z 3;
     1, z 0*z 1+z 0*z 3+z 1*z 3, z 0*z 1*z 3;
     1, z 0*z 1+z 0*z 2+z 1*z 2, z 0*z 1*z 2]

def markedJacobian (z : Fin 4 → F) : Matrix (Fin 3) (Fin 3) F := fun a j =>
  (1+z a.castSucc)^2 * colorGradient z a.castSucc j -
    (1+z 3)^2 * colorGradient z 3 j

set_option maxHeartbeats 1800000 in
theorem markedJacobian_det (z : Fin 4 → F) :
    (markedJacobian z).det = colorVand z * (2+e1 z-e3 z-2*e4 z) := by
  rw [Matrix.det_fin_three]
  change _ = colorVand z * (2+(z 0+z 1+z 2+z 3)-e3 z-2*e4 z)
  simp [markedJacobian, colorGradient, colorVand, e3, e4, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem map_markedJacobian {L : Type*} [CommRing L] (f : F →+* L) (z : Fin 4 → F) :
    f.mapMatrix (markedJacobian z) = markedJacobian (fun i => f (z i)) := by
  ext a j
  fin_cases a <;> fin_cases j <;> simp [markedJacobian,colorGradient]

section Field
variable {F : Type*} [Field F]

theorem amplitude_factor (q : Fin 3 → F) (h : ∀ i, 1-simplex q i ≠ 0) :
    let z := normalizedColors q
    2+e1 z-e3 z-2*e4 z = ∏ i : Fin 4, (1+z i) := by
  let a := simplex q 0
  let b := simplex q 1
  let c := simplex q 2
  let d := simplex q 3
  have hd : d = 1-(a+b+c) := by
    have h0 : a=q 0 := by apply Fin.snoc_castSucc (i := (0 : Fin 3))
    have h1 : b=q 1 := by apply Fin.snoc_castSucc (i := (1 : Fin 3))
    have h2 : c=q 2 := by apply Fin.snoc_castSucc (i := (2 : Fin 3))
    have h3 : d=1-∑ i, q i := by apply Fin.snoc_last
    rw [h0,h1,h2,h3,Fin.sum_univ_three]
  let Z (x : F) := x/(1-x)
  have hi (x : F) (hx : 1-x≠0) : 1+Z x = (1-x)⁻¹ := by unfold Z; field_simp [hx]; ring
  change 2+(Z a+Z b+Z c+Z d)-
    (Z a*Z b*Z c+Z a*Z b*Z d+Z a*Z c*Z d+Z b*Z c*Z d)-
    2*(Z a*Z b*Z c*Z d) = _
  rw [Fin.prod_univ_four]
  change _ = (1+Z a)*(1+Z b)*(1+Z c)*(1+Z d)
  rw [hi a (h 0), hi b (h 1), hi c (h 2), hi d (h 3)]
  dsimp only [Z]
  field_simp [show 1-a ≠ 0 from h 0, show 1-b ≠ 0 from h 1, show 1-c ≠ 0 from h 2,
    show 1-d ≠ 0 from h 3]
  rw [hd]
  ring

/-- The inverse Jacobian is regular at every admissible marked color tuple. -/
theorem markedJacobian_ne (q : Fin 3 → F) (h : ∀ i, 1-simplex q i ≠ 0)
    (hc : colorVand (normalizedColors q) ≠ 0) : (markedJacobian (normalizedColors q)).det ≠ 0 := by
  rw [markedJacobian_det, amplitude_factor q h]
  apply mul_ne_zero hc
  apply prod_ne_zero_iff.mpr
  intro i _
  have he : 1+normalizedColors q i = (1-simplex q i)⁻¹ := by
    unfold normalizedColors
    field_simp [h i]
    ring
  rw [he]
  exact inv_ne_zero (h i)

variable {K : Type*} [Field K] [Algebra K F]

private def slope (a : Fin 3) (i : Fin 4) : F :=
  if i=a.castSucc then 1 else if i=Fin.last 3 then -1 else 0

theorem partial_simplex (q : Fin 3 → F) (p : Fin 3 → Derivation K F F)
    (hp : ∀ i j, p i (q j) = if j=i then 1 else 0) (a : Fin 3) (i : Fin 4) :
    p a (simplex q i) = slope a i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [simplex, Fin.snoc_last, map_sub, map_sum]
    have hn : (3 : Fin 4) ≠ a.castSucc := (Fin.castSucc_ne_last a).symm
    simp [slope, hp, hn]
  · rw [simplex, Fin.snoc_castSucc]
    have hn : j.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last j
    simp [slope, hp, hn]

theorem partial_normalized (q : Fin 3 → F) (p : Fin 3 → Derivation K F F)
    (hp : ∀ i j, p i (q j) = if j=i then 1 else 0) (h : ∀ i, 1-simplex q i ≠ 0)
    (a : Fin 3) (i : Fin 4) :
    p a (normalizedColors q i) = slope a i * (1+normalizedColors q i)^2 := by
  unfold normalizedColors
  rw [Derivation.leibniz_div, map_sub, Derivation.map_one_eq_zero, partial_simplex q p hp]
  simp only [smul_eq_mul, zero_sub]
  field_simp [h i]
  ring

set_option maxHeartbeats 1000000 in
theorem parameter_jacobian (q : Fin 3 → F) (p : Fin 3 → Derivation K F F)
    (hp : ∀ i j, p i (q j) = if j=i then 1 else 0) (h : ∀ i, 1-simplex q i ≠ 0) :
    jacobian p (colorCoordinates (normalizedColors q)) = markedJacobian (normalizedColors q) := by
  let z := normalizedColors q
  have hz (a : Fin 3) (i : Fin 4) : p a (z i) = slope a i*(1+z i)^2 := partial_normalized q p hp h a i
  have h1 : e1 z = z 0+z 1+z 2+z 3 := rfl
  change jacobian p (colorCoordinates z) = markedJacobian z
  ext a k
  fin_cases a <;> fin_cases k <;>
    simp [jacobian,colorCoordinates,markedJacobian,colorGradient,h1,e3,e4,Derivation.leibniz,
      smul_eq_mul,hz,slope] <;> ring

variable [CharZero F]

/-- Independent formal parameters automatically avoid all four Möbius poles
and produce four pairwise distinct normalized colors in the rational field. -/
private def slopeZ (a : Fin 3) (i : Fin 4) : ℤ :=
  if i=a.castSucc then 1 else if i=Fin.last 3 then -1 else 0

private theorem cast_slope (a : Fin 3) (i : Fin 4) : (slopeZ a i : F) = slope a i := by
  unfold slopeZ slope
  split_ifs <;> norm_num

private theorem nonzero_slopes : ∀ i : Fin 4, ∃ a, slopeZ a i ≠ 0 := by decide
private theorem separate_slopes : ∀ i j : Fin 4, i ≠ j → ∃ a, slopeZ a i ≠ slopeZ a j := by decide

theorem generic_marked_regular (q : Fin 3 → F) (p : Fin 3 → Derivation K F F)
    (hp : ∀ i j, p i (q j) = if j=i then 1 else 0) :
    (∀ i, 1-simplex q i ≠ 0) ∧ colorVand (normalizedColors q) ≠ 0 := by
  have den (i : Fin 4) : 1-simplex q i ≠ 0 := by
    intro he
    have hz (a : Fin 3) : slope (F := F) a i = 0 := by
      have hh := congrArg (p a) he
      simpa [map_sub, partial_simplex q p hp] using hh
    obtain ⟨a,ha⟩ := nonzero_slopes i
    exact (Int.cast_ne_zero.mpr ha : (slopeZ a i : F) ≠ 0) ((cast_slope a i).trans (hz a))
  have hinj : Function.Injective (simplex q) := by
    intro i j he
    have hh (a : Fin 3) : slope (F := F) a i = slope a j := by
      simpa only [partial_simplex q p hp] using congrArg (p a) he
    by_contra ne
    obtain ⟨a,ha⟩ := separate_slopes i j ne
    exact ha (Int.cast_inj.mp (show (slopeZ a i : F) = (slopeZ a j : F) by
      rw [cast_slope,cast_slope,hh a]))
  have hc : Function.Injective (normalizedColors q) := by
    intro i j he
    apply hinj
    unfold normalizedColors at he
    field_simp [den i,den j] at he
    linear_combination he
  refine ⟨den, ?_⟩
  unfold colorVand
  repeat' apply mul_ne_zero
  all_goals apply sub_ne_zero.mpr; apply hc.ne; decide

end Field
end P10_A264947.Type4
