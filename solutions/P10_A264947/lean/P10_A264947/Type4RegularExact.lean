import P10_A264947.Type4EulerBasis

/-! Transverse primitives in a specified subalgebra, including differentiation
and cancellation of the archived type-4 Ore multiplier. -/
namespace P10_A264947.Type4.Hermite
open Grid Mellin EulerAction Finset

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Both primitives lie in the chosen subalgebra of the ambient function field. -/
def ExactIn (S : Subalgebra K F) (P : ClosedPeriod K F) (f : F) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, f = P.dx x + P.dy y

theorem plus_mem_exact {S : Subalgebra K F} {P : ClosedPeriod K F} {f g : F}
    (hf : ExactIn S P f) (hg : ExactIn S P g) : ExactIn S P (f+g) := by
  obtain ⟨x, hx, y, hy, he⟩ := hf
  obtain ⟨u, hu, v, hv, he'⟩ := hg
  exact ⟨x+u, S.add_mem hx hu, y+v, S.add_mem hy hv, by rw [he,he',map_add,map_add]; ring⟩

theorem scaled_exact {S : Subalgebra K F} {P : ClosedPeriod K F} {a f : F}
    (hf : ExactIn S P f) (ha : a ∈ S) (hx : P.dx a = 0) (hy : P.dy a = 0) :
    ExactIn S P (a*f) := by
  obtain ⟨x, h₁, y, h₂, he⟩ := hf
  refine ⟨a*x, S.mul_mem ha h₁, a*y, S.mul_mem ha h₂, ?_⟩
  rw [he, Derivation.leibniz, Derivation.leibniz, hx, hy]
  simp [smul_eq_mul, mul_add]

theorem sum_exact {S : Subalgebra K F} {P : ClosedPeriod K F} {ι : Type*}
    (I : Finset ι) (f : ι → F) (hf : ∀ i∈I, ExactIn S P (f i)) :
    ExactIn S P (∑ i∈I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, S.zero_mem, 0, S.zero_mem, by simp⟩
  | insert i I hi ih =>
    rw [sum_insert hi]
    exact plus_mem_exact (hf i (mem_insert_self ..)) (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem derive_exact {S : Subalgebra K F} {P : ClosedPeriod K F} {f : F}
    (D : Derivation K F F) (hS : ∀ a ∈ S, D a ∈ S)
    (hx : Function.Commute D P.dx) (hy : Function.Commute D P.dy) (hf : ExactIn S P f) :
    ExactIn S P (D f) := by
  obtain ⟨x,h₁,y,h₂,he⟩ := hf
  exact ⟨D x, hS _ h₁, D y, hS _ h₂, by rw [he,map_add,hx x,hy y]⟩

theorem ordinary_mem_exact_of_order (N : ℕ) (S : Subalgebra K F) (P : ClosedPeriod K F)
    (D : Derivation K F F) (hS : ∀ a ∈ S, D a ∈ S) (cx : Function.Commute D P.dx)
    (cy : Function.Commute D P.dy) (φ : F) (form : ℕ → F) (coeff : Fin (N+1) → F)
    (init : ExactIn S P (φ-form 0)) (steps : ∀ k : Fin N, ExactIn S P (D (form k.val)-form (k.val+1)))
    (hc : ∀ i, coeff i ∈ S) (hx : ∀ i, P.dx (coeff i) = 0) (hy : ∀ i, P.dy (coeff i) = 0)
    (term : ExactIn S P (∑ i, coeff i * form i.val)) :
    ExactIn S P (∑ i, coeff i * D^[i.val] φ) := by
  have iter (k : ℕ) : k ≤ N → ExactIn S P (D^[k] φ - form k) := by
    induction k with
    | zero => exact fun _ => init
    | succ k ih =>
      intro hk
      have he := plus_mem_exact (derive_exact D hS cx cy (ih (by omega))) (steps ⟨k, by omega⟩)
      rw [Function.iterate_succ_apply']
      simpa only [map_sub, sub_add_sub_cancel] using he
  have diff := sum_exact univ (fun i : Fin (N+1) => coeff i*(D^[i.val] φ-form i.val))
    (fun i _ => scaled_exact (iter i.val (by omega)) (hc i) (hx i) (hy i))
  have he := plus_mem_exact diff term
  simpa only [mul_sub, sum_sub_distrib,sub_add_cancel] using he

theorem ordinary_mem_exact (S : Subalgebra K F) (P : ClosedPeriod K F)
    (D : Derivation K F F) (hS : ∀ a ∈ S, D a ∈ S) (cx : Function.Commute D P.dx)
    (cy : Function.Commute D P.dy) (φ : F) (form : ℕ → F) (coeff : Fin 7 → F)
    (init : ExactIn S P (φ-form 0)) (steps : ∀ k : Fin 6, ExactIn S P (D (form k.val)-form (k.val+1)))
    (hc : ∀ i, coeff i ∈ S) (hx : ∀ i, P.dx (coeff i) = 0) (hy : ∀ i, P.dy (coeff i) = 0)
    (term : ExactIn S P (∑ i, coeff i * form i.val)) :
    ExactIn S P (∑ i, coeff i * D^[i.val] φ) :=
  ordinary_mem_exact_of_order 6 S P D hS cx cy φ form coeff init steps hc hx hy term

theorem val_mem (S : Subalgebra K F) {t : F} (ht : t ∈ S) (p : List ℤ) : val t p ∈ S := by
  induction p with
  | nil => exact S.zero_mem
  | cons c p ih => exact S.add_mem (S.intCast_mem c) (S.mul_mem ht ih)

variable [CharZero F]

theorem compressed_mem_exact (check : Checks.ore4_check = true) (S : Subalgebra K F)
    (P : ClosedPeriod K F) (D : Derivation K F F) (φ : F) (v : Axis → F)
    (ht : v .t = (P.t : F)) (htS : (P.t : F) ∈ S) (hθ : ∀ f, P.theta f = (P.t : F)*D f)
    (cx : Function.Commute P.theta P.dx) (cy : Function.Commute P.theta P.dy)
    (hS : ∀ a ∈ S, P.theta a ∈ S) (pole : val (P.t : F) denominator ≠ 0)
    (hinv : (val (P.t : F) denominator)⁻¹ ∈ S)
    (h : ExactIn S P (∑ k : Fin 7, (operatorRow k).eval v * D^[k.val] φ)) :
    ExactIn S P (action P type4Q φ) := by
  have hbase : ExactIn S P (action P baseTheta φ) := by
    rw [baseTheta_action P D hθ v ht φ]
    exact scaled_exact h (S.pow_mem htS _) (by simp [P.dx_t]) (by simp [P.dy_t])
  have iterate (j : ℕ) : ExactIn S P (P.theta^[j] (action P baseTheta φ)) := by
    induction j with
    | zero => exact hbase
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact derive_exact _ hS cx cy ih
  have hscale : ExactIn S P (val (P.t : F) denominator ^ 19 * action P type4Q φ) := by
    rw [compression_action check P φ]
    apply sum_exact
    intro j _
    exact scaled_exact (iterate j) (val_mem S htS _) (val_constant P.dx _ P.dx_t _)
      (val_constant P.dy _ P.dy_t _)
  have const (D' : Derivation K F F) (hd : D' (P.t : F) = 0) :
      D' ((val (P.t : F) denominator)⁻¹ ^ 19) = 0 := by
    rw [Derivation.leibniz_pow, Derivation.leibniz_inv, val_constant D' _ hd]
    simp
  have he := scaled_exact hscale (S.pow_mem hinv 19) (const _ P.dx_t) (const _ P.dy_t)
  simpa only [← mul_assoc, ← mul_pow, inv_mul_cancel₀ pole, one_pow, one_mul] using he

end P10_A264947.Type4.Hermite
