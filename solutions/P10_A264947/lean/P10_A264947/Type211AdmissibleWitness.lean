import P10_A264947.Type211AdmissibleDivisor
import P10_A264947.Type211AdmissibleArchive
import P10_A264947.ColorRealization

namespace P10_A264947.Type211.Admissible
open Grid RowSpectrum Finset P10_A264947.Admissible

def archive : PairKind → List Expr
  | .orbit211 => archive211
  | .orbit31 => archive31

def referenceCoordinates : PairKind → Fin 4 → Fin 4 → Axis → ℚ
  | .orbit211 => sampleCoords
  | .orbit31 => sampleCoords31

def ArchiveRegular (k : PairKind) (v : Axis → ℂ) : Prop := ∀ e∈archive k, e.eval v≠0

theorem archive_xFree (k : PairKind) (e : Expr) (he : e ∈ archive k) : xFree e=true := by
  cases k
  · exact archive211_checks.1 _ he
  · exact archive31_checks.1 _ he

theorem reference_nonzero (k : PairKind) (e : Expr) (he : e ∈ archive k) (i j : Fin 4) (hij : i≠j) :
    e.eval (referenceCoordinates k i j)≠0 := by
  cases k
  · exact archive211_checks.2 i j hij e he
  · exact archive31_checks.2 i j hij e he

noncomputable section
def referenceRoots (a : ℂ) (i : Fin 4) : ℂ := a * (sampleRoots i : ℂ)

private theorem reference_product (a : ℂ) (ha : a^4=1/660) :
    ∏ i,referenceRoots a i = -3 := by
  rw [Fin.prod_univ_four]
  change (a*((2:ℚ):ℂ))*(a*((5:ℚ):ℂ))*(a*((11:ℚ):ℂ))*(a*((-18:ℚ):ℂ)) = -3
  calc
    _ = -1980*a^4 := by norm_num; ring
    _ = -3 := by rw [ha]; norm_num

private theorem reference_sum (a : ℂ) : e1 (referenceRoots a)=0 := by
  change referenceRoots a 0+referenceRoots a 1+referenceRoots a 2+referenceRoots a 3=0
  change a*((2:ℚ):ℂ)+a*((5:ℚ):ℂ)+a*((11:ℚ):ℂ)+a*((-18:ℚ):ℂ)=0
  norm_num
  ring

private theorem reference_chart (k : PairKind) (a : ℂ) (ha : a^4=1/660) (i j : Fin 4) :
    pairChart k (referenceRoots a) i j = fun b => ((referenceCoordinates k i j b:ℚ):ℂ) := by
  have a0 : a≠0 := by intro h; rw [h] at ha; norm_num at ha
  have nz (t : Fin 4) : (sampleRoots t:ℂ) ≠ 0 := by fin_cases t <;> norm_num [sampleRoots]
  let x : ℂ := sampleRoots i
  let y : ℂ := sampleRoots j
  have hx : x≠0 := nz i
  have hy : y≠0 := nz j
  have ratio : a*y/(a*x)=y/x := by field_simp [hx,a0]
  have power : 1/(a*x)^4=660/x^4 := by rw [mul_pow,ha]; field_simp [hx]
  have mixed : 1/((a*x)^3*(a*y))=660/(x^3*y) := by
    rw [show (a*x)^3*(a*y)=a^4*(x^3*y) by ring,ha]
    field_simp [hx,hy]
  rw [pairChart_value k _ (reference_product a ha)]
  cases k <;> funext b <;> cases b <;>
    simp only [referenceCoordinates,sampleCoords,sampleCoords31,coords,referenceRoots,
      Rat.cast_zero,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_mul] <;>
    first | rfl | exact ratio | exact power | exact mixed |
      (change -(a*y/(a*x))/3 = -(y/x)/3; rw [ratio])

/-- By realizing the reference elementary coefficients as four complex colors
of product one, each nonzero twelve-pair evaluation gives a nonzero Laurent
polynomial in the actual color weights. -/
theorem rootDivisor_ne_of_reference (k : PairKind) (e : Expr)
    (ok : ∀ i j : Fin 4, i≠j → e.eval (referenceCoordinates k i j)≠0) :
    rootDivisor k e ≠ 0 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (1/660 : ℂ) (n := 4) (by decide)
  let l := referenceRoots a
  obtain ⟨w,_,hwE,hwF,hw4⟩ := ColorRealization.exists_colors 0 (-(e2 l)) (e3 l/2) 1
  have hw : ∏ i,w i=1 := by simpa only [Fin.prod_univ_four,e4] using hw4
  have hc : elementaryTuple l = spectrumParameters (e2 w) (e3 w) := by
    funext i
    fin_cases i
    · exact reference_sum a
    · change e2 l= -(e2 w); rw [hwE,neg_neg]
    · change e3 l=2*e3 w; rw [hwF]; ring
    · change e4 l= -3
      simpa only [Fin.prod_univ_four,e4] using reference_product a ha
  have hn : pairNorm k e l ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    by_cases hij : i=j
    · simp [hij]
    · rw [if_neg hij,show pairChart k l i j = _ from reference_chart k a ha i j]
      have hh := Expr.map_eval (Rat.castHom ℂ) (referenceCoordinates k i j) e
      change ((e.eval (referenceCoordinates k i j) : ℚ):ℂ) =
        e.eval (fun b => ((referenceCoordinates k i j b:ℚ):ℂ)) at hh
      rw [← hh]
      exact_mod_cast ok i j hij
  intro hz
  apply hn
  rw [← rootDivisor_value k e w l hw hc,hz]
  simp [P10_A264947.Admissible.value]

theorem archive_divisor_ne (k : PairKind) (e : Expr) (he : e ∈ archive k) :
    rootDivisor k e ≠ 0 := rootDivisor_ne_of_reference k e (reference_nonzero k e he)

end
end P10_A264947.Type211.Admissible
