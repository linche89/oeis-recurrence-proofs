import P10_A264947.Type211AdmissibleWitness
import P10_A264947.Type4RegularSheet

namespace P10_A264947.Type211.Admissible
open Finset Grid RowSpectrum RegularSpectrum P10_A264947.Admissible

noncomputable section

def pairDivisors : Finset Laurent3 :=
  ((archive211.map (rootDivisor .orbit211)) ++ (archive31.map (rootDivisor .orbit31))).toFinset

theorem pairDivisors_nonzero (p : Laurent3) (h : p ∈ pairDivisors) : p≠0 := by
  rw [pairDivisors,List.mem_toFinset,List.mem_append] at h
  rcases h with h|h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact archive_divisor_ne .orbit211 e he
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact archive_divisor_ne .orbit31 e he

theorem rootDivisor_mem (k : PairKind) (e : Expr) (he : e ∈ archive k) :
    rootDivisor k e ∈ pairDivisors := by
  rw [pairDivisors,List.mem_toFinset,List.mem_append]
  cases k
  · exact Or.inl (List.mem_map.mpr ⟨e,he,rfl⟩)
  · exact Or.inr (List.mem_map.mpr ⟨e,he,rfl⟩)

def actualCoordinates (k : PairKind) (w : Fin 4 → ℂ) (u v : ℂ) : Axis → ℂ :=
  match k with
  | .orbit211 => coords (e1 w/u) (1/u^4) (-(v/u)/3)
  | .orbit31 => coords (e1 w/u) (v/u) (1/(u^3*v))

private theorem index_of_root (w l : Fin 4 → ℂ) (hw : e4 w=1) (hl : Function.Injective l)
    (hr : ∀ i,l i^4=e2 w*l i^2+2*e3 w*l i+3) (u : ℂ) (hu : u^4=e2 w*u^2+2*e3 w*u+3) :
    ∃ i,l i=u := by
  have hs : ∀ i,l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w := by simpa only [hw,mul_one] using hr
  have poly := congrArg (Polynomial.eval u) (root_poly w l hl hs)
  simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_prod,hw,mul_one,hu,sub_self] at poly
  obtain ⟨i,_,zero⟩ := Finset.prod_eq_zero_iff.mp poly.symm
  exact ⟨i,(sub_eq_zero.mp zero).symm⟩

/-- A single finite set of Laurent conditions suffices for all archived poles,
on every ordered pair of distinct roots and with the actual color-dependent X. -/
theorem archive_on_roots (w : Fin 4 → ℂ) (hw : ∏ i,w i=1)
    (hd : disc (e2 w) (e3 w)≠0)
    (ha : ∀ p∈pairDivisors,P10_A264947.Admissible.value p w ≠ 0) {u v : ℂ}
    (huv : u≠v) (hu : u^4=e2 w*u^2+2*e3 w*u+3) (hv : v^4=e2 w*v^2+2*e3 w*v+3)
    (k : PairKind) : ArchiveRegular k (actualCoordinates k w u v) := by
  obtain ⟨l,hl,hr⟩ := exists_simple_roots _ _ hd
  have hw4 : e4 w=1 := by simpa only [e4,Fin.prod_univ_four] using hw
  obtain ⟨i,rfl⟩ := index_of_root w l hw4 hl hr u hu
  obtain ⟨j,rfl⟩ := index_of_root w l hw4 hl hr v hv
  have hlp : ∏ i,l i = -3 := by
    have h := root_product w l hl (fun i => by simpa only [hw4,mul_one] using hr i)
    simpa [hw4] using h
  intro e he
  have h := rootDivisor_nonvanishing k e w l hw hl hr (ha _ (rootDivisor_mem k e he))
    (i:=i) (j:=j) (by intro eq; exact huv (congrArg l eq))
  rw [pairChart_value k l hlp i j] at h
  cases k <;> unfold actualCoordinates <;>
    rw [xFree_eval _ _ _ _ (archive_xFree _ _ he)] <;> exact h

structure JointTorus (r : Fin 4 → ℝ) : Prop where
  positive : ∀ i,0<r i
  product : ∏ i,r i=1
  large : LargeRadii r
  regular : TorusComponents.IsRegular (fun i => (r i:ℂ))
  type4 : ∀ (θ : Phase) (u : ℂ), let w := torusWeights (fun i => (r i:ℂ)) θ
    u^4=e2 w*u^2+2*e3 w*u+3 → Type4.RegularSheet w u
  pair : ∀ (θ : Phase) (u v : ℂ), let w := torusWeights (fun i => (r i:ℂ)) θ
    u≠v → u^4=e2 w*u^2+2*e3 w*u+3 → v^4=e2 w*v^2+2*e3 w*v+3 →
    ∀ k, ArchiveRegular k (actualCoordinates k w u v)
  decomposition : ∀ n : ℕ,0<n → (a n:ℂ) = ∑ j,TorusComponents.component (fun i => (r i:ℂ)) j n

/-- Choose one product-one torus for type 4, both ordered-pair types, and
any additional finite set of nonzero Laurent divisors. -/
theorem exists_joint_torus (ps : Finset Laurent3) (hs : ∀ p∈ps, p≠0) :
    ∃ r : Fin 4 → ℝ, JointTorus r ∧ Avoids r ps := by
  classical
  obtain ⟨r,hlarge,hpos,hprod,avoid,hreg,h4,hsum⟩ := Type4.exists_regular_sheets_large (ps ∪ pairDivisors)
    (by intro p hp; rcases mem_union.mp hp with h|h; exact hs _ h; exact pairDivisors_nonzero _ h)
  refine ⟨r,⟨hpos,hprod,hlarge,hreg,h4,?_,hsum⟩,fun p hp => avoid p (mem_union_left _ hp)⟩
  intro θ u v w huv hu hv k
  have prod : ∏ i,(r i:ℂ)=1 := by exact_mod_cast hprod
  exact archive_on_roots w (prod_torusWeights _ prod θ) (hreg θ)
    (fun p hp => avoid p (mem_union_right _ hp) θ) huv hu hv k

end
end P10_A264947.Type211.Admissible
