import P10_A264947.OreReduction

namespace P10_A264947.Ore
open Finset Polynomial

/-- A forward operator given by integer coefficient rows annihilates a
rational sequence on the ray where the pair frames are started. -/
def Satisfies (op : List (List ℤ)) (u : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → (∑ k ∈ range op.length,
    (Actual41.evalRow (op.getD k []) n : ℚ) * u (n+k)) = 0

noncomputable def formalRows (N : ℕ) (a : List (List ℤ)) : Vector ℤ[X] N :=
  Vector.ofFn (fun k : Fin N => shifted (a.getD k.val []) 0)

noncomputable def formalKernel (s : ℕ) (K : List (List ℤ)) (j k : ℕ) : ℤ[X] :=
  if k ≤ s then shifted (K.getD k []) j else 0

def integerRows (N : ℕ) (a : List (List ℤ)) (n : ℕ) : Vector ℤ N :=
  Vector.ofFn (fun k : Fin N => Actual41.evalRow (a.getD k.val []) n)

def integerKernel (s : ℕ) (K : List (List ℤ)) (n j k : ℕ) : ℤ :=
  if k ≤ s then Actual41.evalRow (K.getD k []) (n+j) else 0

private theorem evaluate_rows (N : ℕ) (A : List (List ℤ)) (n : ℕ) :
    (formalRows N A).map (Polynomial.eval (n : ℤ)) = integerRows N A n := by
  ext i hi
  simp [formalRows, integerRows, eval_shifted]

private theorem evaluate_kernel (s : ℕ) (K : List (List ℤ)) (n j k : ℕ) :
    (formalKernel s K j k).eval (n : ℤ) = integerKernel s K n j k := by
  by_cases h : k ≤ s <;> simp [formalKernel, integerKernel, eval_shifted, h]

theorem formal_certificate (s t d e : ℕ) (A K : List (List ℤ))
    (ha : ∀ i : Fin (s+t), (A.getD i []).length ≤ d+1)
    (hk : ∀ k : Fin (s+1), (K.getD k []).length ≤ e+1)
    (hs : ∀ n : Fin (d+t*e+1), remainder s (integerKernel s K n) t (integerRows (s+t) A n) =
        Vector.replicate s 0) :
    remainder s (formalKernel s K) t (formalRows (s+t) A) = Vector.replicate s 0 := by
  apply remainder_zero_of_samples s t d e
  · intro j k
    unfold formalKernel
    split
    · have hd := shifted_degree (K.getD k []) j
      have hb := hk ⟨k, by omega⟩
      dsimp at hb; omega
    · simp
  · intro i
    simp only [formalRows, Vector.getElem_ofFn]
    have hd := shifted_degree (A.getD i []) 0
    have hb := ha i
    omega
  · intro n
    simpa only [evaluate_kernel, evaluate_rows] using hs n

theorem integer_certificate (s t : ℕ) (A K : List (List ℤ))
    (h : remainder s (formalKernel s K) t (formalRows (s+t) A) = Vector.replicate s 0) (n : ℕ) :
    remainder s (integerKernel s K n) t (integerRows (s+t) A n) = Vector.replicate s 0 := by
  have hc := map_remainder (Polynomial.evalRingHom (n : ℤ)) s t (formalKernel s K) (formalRows (s+t) A)
  rw [h] at hc
  simpa only [Polynomial.coe_evalRingHom, Vector.map_replicate, Polynomial.eval_zero,
    evaluate_kernel, evaluate_rows] using hc.symm

end P10_A264947.Ore
