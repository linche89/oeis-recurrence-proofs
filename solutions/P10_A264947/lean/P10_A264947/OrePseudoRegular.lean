import P10_A264947.OrePseudo
import P10_A264947.Type4RegularExact

/-! The backward pseudo-division induction also preserves the subalgebra
containing the two transverse primitives. -/
namespace P10_A264947.OrePseudo
open Mellin EulerAction Finset P10_A264947.Kronecker Type4.Hermite

variable {K A : Type*} [Field K] [Field A] [Algebra K A]

theorem exactIn_of_remainder (S : Subalgebra K A) (P : ClosedPeriod K A) (φ : A) (r n : ℕ)
    (lc : List ℤ) (F : ℕ → ℕ → List ℤ) (R : List (List ℤ)) (ht : (P.t:A) ∈ S)
    (hlc : val (P.t:A) lc≠0) (hinv : (val (P.t:A) lc)⁻¹∈S)
    (hlead : ∀ j<n, F j (r+j)=lc)
    (hframes : ∀ j<n, ExactIn S P (∑ k ∈ range (r+j+1), val (P.t:A) (F j k)*P.theta^[k] φ))
    (he : ExactIn S P (applyRow P φ r (finish [] subProducts r lc F n R))) :
    ExactIn S P (applyRow P φ (r+n) R) := by
  induction n generalizing R with
  | zero => exact he
  | succ j ih =>
    let M := step [] subProducts r j lc F R
    have hm : ExactIn S P (applyRow P φ (r+j) M) :=
      ih M (fun i hi => hlead i (by omega)) (fun i hi => hframes i (by omega)) he
    have hf := scaled_exact (hframes j (by omega)) (val_mem S ht (R.getD (r+j) []))
      (val_constant P.dx _ P.dx_t _) (val_constant P.dy _ P.dy_t _)
    have h := stage_value P φ r j lc F R (hlead j (by omega))
    change applyRow P φ (r+j) M=_ at h
    have hscaled : ExactIn S P (val (P.t:A) lc*applyRow P φ (r+j+1) R) := by
      rw [show val (P.t:A) lc*applyRow P φ (r+j+1) R = applyRow P φ (r+j) M +
        val (P.t:A) (R.getD (r+j) [])*(∑ k ∈ range (r+j+1), val (P.t:A) (F j k)*P.theta^[k] φ) by linear_combination -h]
      exact plus_mem_exact hm hf
    have hc (U : Derivation K A A) (hu : U (P.t:A)=0) : U ((val (P.t:A) lc)⁻¹)=0 := by
      rw [Derivation.leibniz_inv,val_constant U _ hu]
      simp
    have hfinal := scaled_exact hscaled hinv (hc P.dx P.dx_t) (hc P.dy P.dy_t)
    simpa only [← mul_assoc,inv_mul_cancel₀ hlc, one_mul,Nat.add_assoc] using hfinal

end P10_A264947.OrePseudo
