import P10_A264947.Type22PoleBounds
import Mathlib.Topology.Maps.Proper.Basic

namespace P10_A264947.Type22Chart
open RowSpectrum
noncomputable section

private abbrev TorusParameters := (Fin 4 → ℂ) × Phase

private lemma radial_scale (r : Fin 4 → ℂ) (θ : Phase) (j : Fin 4) :
    torusWeights r θ j = r j*torusWeights (fun _ => 1) θ j := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [torusWeights,Fin.snoc_last,one_mul]
  · simp only [torusWeights,Fin.snoc_castSucc,one_mul]

private theorem coordinate_continuous (j : Fin 4) :
    Continuous (fun q : TorusParameters => torusWeights q.1 q.2 j) := by
  have left : Continuous (fun q : TorusParameters => q.1 j) :=
    (continuous_apply j).comp continuous_fst
  have right : Continuous (fun q : TorusParameters => torusWeights (fun _ => 1) q.2 j) :=
    (continuous_apply j).comp ((continuous_torusWeights (fun _ => 1)).comp continuous_snd)
  exact (left.mul right).congr fun q => (radial_scale q.1 q.2 j).symm

private def jointGap : Set TorusParameters := {q | PairGap (e2 (torusWeights q.1 q.2)) (e3 (torusWeights q.1 q.2))}

private theorem joint_gap_open : IsOpen jointGap := by
  have ef : Continuous (fun w : Fin 4 → ℂ => (e2 w,e3 w)) := by
    unfold e2 e3
    fun_prop
  have joint : Continuous (fun q : TorusParameters => torusWeights q.1 q.2) := continuous_pi coordinate_continuous
  exact open_pairGap.preimage (ef.comp joint)

/-- An open neighborhood of the base radii satisfies the same parameter gap
uniformly over the whole compact torus. -/
theorem open_gap_radii : IsOpen {r : Fin 4 → ℂ | ∀ θ : Phase,
    PairGap (e2 (torusWeights r θ)) (e3 (torusWeights r θ))} := by
  have hb := isClosedMap_fst_of_compactSpace (X:=Fin 4 → ℂ) (Y:=Phase) _ joint_gap_open.isClosed_compl
  have eq : {r : Fin 4 → ℂ | ∀ θ : Phase, PairGap (e2 (torusWeights r θ)) (e3 (torusWeights r θ))} =
      (Prod.fst '' jointGapᶜ)ᶜ := by
    ext r
    constructor
    · intro hr h
      obtain ⟨⟨r',θ⟩,hn,he⟩ := h
      change r'=r at he
      subst r'
      exact hn (hr θ)
    · intro h θ
      by_contra hn
      exact h ⟨(r,θ),hn,rfl⟩
  rw [eq]
  exact hb.isOpen_compl

end
end P10_A264947.Type22Chart
