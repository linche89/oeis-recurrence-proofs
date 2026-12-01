import P10_A264947.Type22TorusPeriod
import P10_A264947.Type22PhysicalDensity
import P10_A264947.Type22MellinIntegral

namespace P10_A264947.Type22.Physical
open RowSpectrum RegularSpectrum TorusComponents QuadraticChart MeasureTheory Finset Type211
noncomputable section
variable {r : Fin 4 → ℂ}

private theorem trace_twice (θ : Phase) (l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, (l i)^4=e2 (torusWeights r θ)*(l i)^2+2*e3 (torusWeights r θ)*l i+3)
    (F : Phase → ℂ → ℂ → ℂ) :
    Type211.pairTrace r (fun p => F p.1 (p.2.1+p.2.2) (p.2.1*p.2.2)) θ =
      2*Type22Chart.pairTrace l (F θ) := by
  unfold Type211.pairTrace
  rw [orderedPairTrace_eq _ l hl hr,Type22Chart.twice_pairTrace]

private theorem trace_moment (T : Torus r) (θ : Phase) (l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, (l i)^4=e2 (torusWeights r θ)*(l i)^2+2*e3 (torusWeights r θ)*l i+3) (n : ℕ) :
    Type211.pairTrace r (fun p => point T p 2^(-(n:ℤ))*(markedChart T).value (amplitude T) p*
      (formMatrix (forms T) p).det) θ =
      (1/2:ℂ)*Type22Chart.pairTrace l (Type22Chart.pulledTerm (torusWeights r θ) n) := by
  let F (η : Phase) := Type22Chart.pulledTerm (torusWeights r η) n
  have same := trace_twice θ l hl hr F
  calc
    _ = Type211.pairTrace r (fun p => (1/4:ℂ)*F p.1 (p.2.1+p.2.2) (p.2.1*p.2.2)) θ := by
      apply Type211.pairTrace_congr T.regular
      intro u v hp
      rw [amplitude_value T _ hp,density_eq T _ hp,point_eq]
      change (Type22Chart.Tc (u*v))^(-(n:ℤ)) *
          (Type22Chart.formNumerator (Type22Chart.Xc (e1 (torusWeights r θ)) (u+v))
            (Type22Chart.Yc (u+v) (u*v)) (Type22Chart.Tc (u*v)) /
            (Type4Chart.colorVand (torusWeights r θ)/(u*v)^3)/4) *
          Type22Chart.angularDensity (torusWeights r θ) (u+v) (u*v) = _
      simp only [F,Type22Chart.pulledTerm,zpow_neg,zpow_natCast,inv_pow]
      ring
    _ = _ := by
      rw [Type211.trace_mul,same]
      dsimp only [F]
      ring

/-- Haar integration over the six symmetric pairs in any labeling of the
four simple roots agrees with the closed Stokes moment and its fixed factor. -/
theorem six_trace_moment (T : Torus r) (l : Phase → Fin 4 → ℂ)
    (hl : ∀ θ, Function.Injective (l θ))
    (hr : ∀ θ i, (l θ i)^4=e2 (torusWeights r θ)*(l θ i)^2+2*e3 (torusWeights r θ)*l θ i+3)
    (n : ℕ) :
    Mellin.moment (closedPeriod T) (n:ℤ) (amplitude T) = (1/2:ℂ) * ∫ θ : Phase,
      Type22Chart.pairTrace (l θ) (Type22Chart.pulledTerm (torusWeights r θ) n) ∂torusMeasure := by
  have trace (θ : Phase) := trace_moment T θ (l θ) (hl θ) (hr θ) n
  calc
    _ = ∫ θ, Type211.pairTrace r (fun p => point T p 2^(-(n:ℤ))*
        (markedChart T).value (amplitude T) p*(formMatrix (forms T) p).det) θ ∂torusMeasure :=
      (markedChart T).moment_eq T.regular radicand_ne (fun p hp => t_ne T p hp) (n:ℤ) (amplitude T)
    _ = _ := by
      simp_rw [trace]
      exact integral_const_mul _ _

/-- The Haar trace over the six unordered pairs is a moment of the actual closed
period. The ordered-pair Stokes period counts each unordered pair twice. -/
theorem component_moment (T : Torus r) (n : ℕ) :
    component r 2 (n+1) = (1/(16*Type22Chart.turn^3):ℂ) *
      Mellin.moment (closedPeriod T) ((n+1:ℕ):ℤ) (amplitude T) := by
  choose l hl hr using fun θ => exists_simple_roots (e2 (torusWeights r θ)) (e3 (torusWeights r θ)) (T.regular θ)
  rw [Type22Chart.component_angular_mellin_at r T.product T.regular T.vand T.gap l hl hr n,
    six_trace_moment T l hl hr (n+1)]
  have nz : Type22Chart.turn ≠ 0 := by
    simp [Type22Chart.turn,Real.pi_ne_zero,Complex.I_ne_zero]
  field_simp [nz] <;> ring

theorem base_component_moment (n : ℕ) :
    component baseRadii 2 (n+1) = (1/(16*Type22Chart.turn^3):ℂ) *
      Mellin.moment (closedPeriod base) ((n+1:ℕ):ℤ) (amplitude base) :=
  component_moment base n

end
end P10_A264947.Type22.Physical
