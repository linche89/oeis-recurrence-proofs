import P10_A264947.Type211AdmissibleTorus
import P10_A264947.Type211TorusRegular
import P10_A264947.Type211TorusSign
import P10_A264947.Type211HermiteAssembly
import P10_A264947.Type31HermiteAssembly
import P10_A264947.Type31SpectralPair
import Mathlib.Data.List.OfFn

namespace P10_A264947.Type211.Admissible
open Grid RowSpectrum RegularSpectrum Finset

noncomputable section

private theorem nil_forall (p : Expr → Prop) : (∀ e∈([] : List Expr),p e) ↔ True :=
  ⟨fun _ => trivial,fun _ => List.forall_mem_nil _⟩

theorem regular211_of_archive (w : Fin 4 → ℂ) (u v : ℂ) (hw : e4 w=1)
    (hd : disc (e2 w) (e3 w)≠0) (huv : u≠v) (hu : u^4=e2 w*u^2+2*e3 w*u+3)
    (hv : v^4=e2 w*v^2+2*e3 w*v+3) (sheet : Type4.RegularSheet w u)
    (poles : ArchiveRegular .orbit211 (actualCoordinates .orbit211 w u v)) :
    let q := actualCoordinates .orbit211 w u v
    Hermite.ChartRegular q (signedRoot w u v) ∧
      EulerAction.val (q .t) CompactEuler.G211 ≠ 0 ∧ EulerAction.val (q .t) CompactEuler.S211 ≠ 0 := by
  let q := actualCoordinates .orbit211 w u v
  change ArchiveRegular .orbit211 q at poles
  change Hermite.ChartRegular q (signedRoot w u v) ∧ _
  simp only [ArchiveRegular,archive,archive211,rootDenominators,List.forall_mem_append,
    List.forall_mem_cons,nil_forall,List.forall_mem_ofFn_iff,and_true,and_assoc] at poles
  obtain ⟨_,_,G,wz,wt,_,_,initial,terminal,red,prim,rel,compactG,compactS⟩ := poles
  have hweight := amplitude_poles w u v hw hd sheet.distinct_colors huv hu hv
  have u0 := sheet.root_ne_zero
  have v0 : v≠0 := by intro h; rw [h] at hv; norm_num at hv
  have hs := signedRoot_sq w u v hw u0 v0 huv hu hv
  have s0 : signedRoot w u v≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (div_ne_zero v0 u0))) sheet.square_root_ne_zero
  have r : -3*q .t=v/u := by change -3*(-(v/u)/3)=v/u; ring
  have x : q .X=e1 w/u := rfl
  have z : q .y=1/u^4 := rfl
  refine ⟨{ toRegular := ⟨by rwa [r,x,z],s0,G,wz,wt,initial,red,prim⟩
            r := by simpa only [r] using hweight.ratio
            z := hweight.scale
            amplitude := by simpa only [r,z] using hweight.amplitude
            jacobian := by simpa only [r,z] using hweight.jacobian
            discriminant_num := by simpa only [r,z] using hweight.discriminant_num
            discriminant_den := by simpa only [r,z] using hweight.discriminant_den
            b1 := by simpa only [r,z] using hweight.b1
            br := by simpa only [r,x,z] using hweight.br
            br_den := by simpa only [r,z] using hweight.br_den
            terminal := terminal
            relation := rel },?_,?_⟩
  · exact (scalarExpr_eval q CompactEuler.G211) ▸ compactG
  · exact (scalarExpr_eval q CompactEuler.S211) ▸ compactS

theorem regular31_of_archive (w : Fin 4 → ℂ) (u v : ℂ) (hw : e4 w=1)
    (huv : u≠v) (hu : u^4=e2 w*u^2+2*e3 w*u+3) (hv : v^4=e2 w*v^2+2*e3 w*v+3)
    (sheet : Type4.RegularSheet w u)
    (poles : ArchiveRegular .orbit31 (actualCoordinates .orbit31 w u v)) :
    let q := actualCoordinates .orbit31 w u v
    Type31.Hermite.ChartRegular q (Type4.spectralSquareRoot w u) ∧
      EulerAction.val (q .t) CompactEuler.G31 ≠ 0 ∧ EulerAction.val (q .t) CompactEuler.S31 ≠ 0 := by
  let q := actualCoordinates .orbit31 w u v
  change ArchiveRegular .orbit31 q at poles
  change Type31.Hermite.ChartRegular q (Type4.spectralSquareRoot w u) ∧ _
  simp only [ArchiveRegular,archive,archive31,List.forall_mem_append,List.forall_mem_cons,
    nil_forall,List.forall_mem_ofFn_iff,and_true,and_assoc] at poles
  obtain ⟨r,t,G,W,_,amp,lead,_,_,_,initial,terminal,compactG,compactS,red,prim,rel⟩ := poles
  refine ⟨{ toRegular := ⟨Type31.signed_discriminant w huv hu hv hw,sheet.square_root_ne_zero,
              G,W,initial,red,prim⟩
            r := r
            t := t
            amplitude := amp
            leading := lead
            terminal := terminal
            relation := rel },?_,?_⟩
  · exact (scalarExpr_eval q CompactEuler.G31) ▸ compactG
  · exact (scalarExpr_eval q CompactEuler.S31) ▸ compactS

theorem JointTorus.regular_pairs {r : Fin 4 → ℝ} (torus : JointTorus r) (θ : Phase) (u v : ℂ)
    (huv : u≠v) (hu : let w := torusWeights (fun i => (r i:ℂ)) θ; u^4=e2 w*u^2+2*e3 w*u+3)
    (hv : let w := torusWeights (fun i => (r i:ℂ)) θ; v^4=e2 w*v^2+2*e3 w*v+3) :
    let w := torusWeights (fun i => (r i:ℂ)) θ
    let q := actualCoordinates .orbit211 w u v
    let p := actualCoordinates .orbit31 w u v
    (Hermite.ChartRegular q (signedRoot w u v) ∧ EulerAction.val (q .t) CompactEuler.G211≠0 ∧
      EulerAction.val (q .t) CompactEuler.S211≠0) ∧
    (Type31.Hermite.ChartRegular p (Type4.spectralSquareRoot w u) ∧
      EulerAction.val (p .t) CompactEuler.G31≠0 ∧ EulerAction.val (p .t) CompactEuler.S31≠0) := by
  let w := torusWeights (fun i => (r i:ℂ)) θ
  have prod : ∏ i,(r i:ℂ) = 1 := by exact_mod_cast torus.product
  have hw : e4 w=1 := by simpa only [e4,Fin.prod_univ_four] using prod_torusWeights _ prod θ
  have h4 := torus.type4 θ u hu
  have p := torus.pair θ u v huv hu hv
  exact ⟨regular211_of_archive w u v hw (torus.regular θ) huv hu hv h4 (p .orbit211),
    regular31_of_archive w u v hw huv hu hv h4 (p .orbit31)⟩

end
end P10_A264947.Type211.Admissible
