import P10_A264947.OreCertificate

namespace P10_A264947.Ore
open Finset

private def entry {R : Type*} [Zero R] {N : ℕ} (a : Vector R N) (i : ℕ) : R :=
  a[i]?.getD 0

private theorem entry_of_lt {R : Type*} [Zero R] {N : ℕ} (a : Vector R N) (i : ℕ) (h : i < N) :
    entry a i = a[i] := by simp [entry, h]

private def action {R : Type*} [CommRing R] {N : ℕ} (a : Vector R N) (u : ℕ → R) : R :=
  ∑ i ∈ range N, entry a i * u i

private theorem window_sum {R : Type*} [CommRing R] (s j : ℕ) (K u : ℕ → R) :
    (∑ i ∈ range (s+j), if j ≤ i then K (i-j) * u i else 0) =
      ∑ k ∈ range s, K k * u (j+k) := by
  rw [Nat.add_comm s j, sum_range_add]
  have hz : (∑ i ∈ range j, if j ≤ i then K (i-j)*u i else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact if_neg (Nat.not_le.mpr (mem_range.mp hi))
  simp [hz]

private theorem action_step {R : Type*} [CommRing R] (s j : ℕ) (K : ℕ → ℕ → R)
    (a : Vector R (s+j+1)) (u : ℕ → R) :
    action (step s j K a) u = K j s * action a u -
      entry a (s+j) * ∑ k ∈ range (s+1), K j k * u (j+k) := by
  have hpart : action (step s j K a) u =
      K j s * (∑ i ∈ range (s+j), entry a i * u i) -
      entry a (s+j)*(∑ i ∈ range (s+j), if j ≤ i then K j (i-j) * u i else 0) := by
    unfold action
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    simp only [entry_of_lt _ _ h, entry_of_lt a i (by omega), entry_of_lt a (s+j) (by omega),
      step, Vector.getElem_ofFn]
    split <;> ring
  rw [hpart, window_sum, action, sum_range_succ, sum_range_succ (fun k => K j k*u (j+k)) s]
  rw [Nat.add_comm j s]
  ring

private theorem action_zero {R : Type*} [CommRing R] [IsDomain R] (s t : ℕ) (K : ℕ → ℕ → R)
    (a : Vector R (s+t)) (u : ℕ → R) (hr : remainder s K t a = Vector.replicate s 0)
    (hn : ∀ j < t, K j s ≠ 0)
    (hK : ∀ j < t, (∑ k ∈ range (s+1), K j k * u (j+k)) = 0) : action a u = 0 := by
  induction t with
  | zero =>
    change a = _ at hr
    rw [hr]
    apply sum_eq_zero
    intro i hi
    rw [entry_of_lt _ _ (mem_range.mp hi), Vector.getElem_replicate, zero_mul]
  | succ j ih =>
    have h := ih (step s j K a) hr (fun k hk => hn k (by omega)) (fun k hk => hK k (by omega))
    rw [action_step, hK j (by omega), mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hn j (by omega))

/-- A zero polynomial pseudo-remainder proves annihilation on every solution
of the right factor wherever its leading coefficient is nonzero. -/
theorem satisfies_of_certificate (s t : ℕ) (A K : List (List ℤ))
    (ha : A.length = s+t) (hk : K.length = s+1)
    (hr : remainder s (formalKernel s K) t (formalRows (s+t) A) = Vector.replicate s 0)
    (hhead : ∀ n : ℕ, 4 ≤ n → Actual41.evalRow (K.getD s []) n ≠ 0)
    (u : ℕ → ℚ) (hKu : Satisfies K u) : Satisfies A u := by
  intro n hn
  let V := (integerRows (s+t) A n).map (Int.castRingHom ℚ)
  let C := fun j k => (integerKernel s K n j k : ℚ)
  have hm := map_remainder (Int.castRingHom ℚ) s t (integerKernel s K n) (integerRows (s+t) A n)
  rw [integer_certificate s t A K hr n] at hm
  have hz : remainder s C t V = Vector.replicate s 0 := by simpa [C, V] using hm.symm
  have hresult := action_zero s t C V (fun k => u (n+k)) hz
  have hlead (j : ℕ) (_ : j < t) : C j s ≠ 0 := by
    simp only [C, integerKernel, le_refl, if_true]
    exact_mod_cast hhead (n+j) (by omega)
  have hrow (j : ℕ) (_ : j < t) : (∑ k ∈ range (s+1), C j k * u (n+(j+k))) = 0 := by
    have hu := hKu (n+j) (by omega)
    rw [hk] at hu
    rw [← hu]
    apply sum_congr rfl
    intro k h
    have hks : k ≤ s := by have := mem_range.mp h; omega
    simp [C, integerKernel, hks, Nat.add_assoc]
  specialize hresult hlead hrow
  unfold action at hresult
  rw [ha, ← hresult]
  apply sum_congr rfl
  intro k h
  simp [V, entry_of_lt _ _ (mem_range.mp h), integerRows]

end P10_A264947.Ore
