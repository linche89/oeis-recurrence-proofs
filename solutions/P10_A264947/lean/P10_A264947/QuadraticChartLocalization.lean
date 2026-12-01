import P10_A264947.QuadraticChartPeriod
import P10_A264947.EllipticRegularAlgebra

namespace P10_A264947.QuadraticChart
open Grid Type4.RationalChart QuadraticAlgebra
noncomputable section
variable {ι : Type*} {δ : F}
variable [Fact (∀ z : F, z^2 ≠ δ + 0*z)]

theorem root_squared : (omega : Cover δ)^2 = algebraMap F (Cover δ) δ := by
  simp only [pow_two,omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]

theorem Domain.root_inverse_mem (G : Domain ι δ) (nz : δ≠0) : (omega : Cover δ)⁻¹ ∈ G.algebra := by
  have hω : (omega : Cover δ) ≠ 0 := by
    intro hz
    apply (map_ne_zero (algebraMap F (Cover δ))).mpr nz
    rw [← root_squared, hz, zero_pow (by decide : 2 ≠ 0)]
  have h : (omega : Cover δ)⁻¹ = algebraMap F _ δ⁻¹ * omega := by
    rw [map_inv₀,← root_squared]
    field_simp
  rw [h]
  exact G.algebra.mul_mem (G.embed_mem _ (fun p => ⟨_,(G.value p).inv (pow_ne_zero 2 (G.root_ne p))⟩)) G.root_mem

theorem Domain.localization_le (G : Domain ι δ) (nz : δ≠0) {J : Type*} (poles : J → Expr)
    (hn : ∀ p j, (poles j).eval (atCoords (G.point p)) ≠ 0) (c : ℂ) :
    Elliptic.chartSubalgebra ℂ poles (coverCoords δ) (algebraMap ℂ (Cover δ) c*omega) ≤ G.algebra := by
  apply Algebra.adjoin_le
  rintro _ ⟨g,rfl⟩
  have coord (a : Axis) : coverCoords δ a ∈ G.algebra :=
    G.embed_mem _ fun i => ⟨_,chartValue (G.point i) (.var a)⟩
  cases g with
  | X => exact coord .X
  | y => exact coord .y
  | t => exact coord .t
  | root => exact G.algebra.mul_mem (G.algebra.algebraMap_mem c) G.root_mem
  | rootInv =>
    change (algebraMap ℂ (Cover δ) c*omega)⁻¹ ∈ G.algebra
    rw [mul_inv_rev,← map_inv₀]
    exact G.algebra.mul_mem (G.root_inverse_mem nz) (G.algebra.algebraMap_mem _)
  | poleInv j =>
    change ((poles j).eval (coverCoords δ))⁻¹ ∈ G.algebra
    rw [eval_cover,← map_inv₀]
    exact G.embed_mem _ fun i => ⟨_,(chartValue (G.point i) _).inv (hn i j)⟩

end
end P10_A264947.QuadraticChart
