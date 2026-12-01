import P10_A264947.QuadraticChartLocalization

namespace P10_A264947.QuadraticChart
open Grid Type4.RationalChart QuadraticAlgebra
noncomputable section

variable {ι : Type*} {δ : F} [Fact (∀ z : F, z^2 ≠ δ + 0*z)]

theorem cover_nonzero_at (q : Fin 3 → ℂ) (e : Expr) (h : e.eval (atCoords q) ≠ 0) :
    e.eval (coverCoords δ) ≠ 0 := by
  rw [eval_cover]
  exact (map_ne_zero (algebraMap F _)).mpr ((chartValue q e).ne_zero h)

/-- The normalized weight N/(H s) is regular wherever the scalar
denominator and the chosen signed root are both nonzero. -/
def Domain.weight (G : Domain ι δ) (nz : δ≠0) (N H : Expr)
    (hn : ∀ p, H.eval (atCoords (G.point p))≠0) : G.algebra :=
  ⟨N.eval (coverCoords δ)/H.eval (coverCoords δ)/(omega : Cover δ),by
    rw [div_eq_mul_inv,div_eq_mul_inv,eval_cover,eval_cover,← map_inv₀]
    apply G.algebra.mul_mem _ (G.root_inverse_mem nz)
    exact G.algebra.mul_mem (G.embed_mem _ fun p => ⟨_,chartValue (G.point p) N⟩)
      (G.embed_mem _ fun p => ⟨_,(chartValue (G.point p) H).inv (hn p)⟩)⟩

theorem Domain.eval_weight (G : Domain ι δ) (nz : δ≠0) (N H : Expr)
    (hn : ∀ p, H.eval (atCoords (G.point p))≠0) (p : ι) :
    G.evaluation p (G.weight nz N H hn) =
      N.eval (atCoords (G.point p))/H.eval (atCoords (G.point p))/G.root p := by
  let point := G.point p
  have number (e : Expr) : e.eval (coverCoords δ) ∈ G.algebra := by
    rw [eval_cover]
    exact G.embed_mem _ fun i => ⟨_,chartValue _ _⟩
  let scalar (e : Expr) : G.algebra := ⟨_,number e⟩
  let root : G.algebra := ⟨omega,G.root_mem⟩
  have hz : HasValue point 0 0 := by simpa using HasValue.const point 0
  have ho : HasValue point 1 1 := by simpa using HasValue.const point 1
  have ev (e : Expr) : G.evaluation p (scalar e)=e.eval (atCoords point) := by
    change sheetValue point (G.root p) (e.eval (coverCoords δ))=_
    simp [eval_cover,sheetValue,(chartValue point e).value_eq,hz.value_eq]
  have er : G.evaluation p root=G.root p := by
    change sheetValue point (G.root p) (omega:Cover δ)=_
    simp [sheetValue,hz.value_eq,ho.value_eq]
  have H0 := cover_nonzero_at (δ:=δ) point H (hn p)
  have rt : (omega : Cover δ)≠0 := by
    intro h
    have he := congrArg QuadraticAlgebra.im h
    simp at he
  have iden : G.weight nz N H hn * root * scalar H = scalar N := by
    apply Subtype.ext
    change N.eval (coverCoords δ)/H.eval (coverCoords δ)/(omega:Cover δ)*omega*H.eval (coverCoords δ) = _
    rw [div_mul_cancel₀ _ rt,div_mul_cancel₀ _ H0]
  have he := congrArg (G.evaluation p) iden
  simp only [map_mul,ev,er] at he
  apply (eq_div_iff (G.root_ne p)).mpr
  exact (eq_div_iff (hn p)).mpr he

end
end P10_A264947.QuadraticChart
