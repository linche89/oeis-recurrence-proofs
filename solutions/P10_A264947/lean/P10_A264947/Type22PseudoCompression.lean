import P10_A264947.OrePseudo
import P10_A264947.Type22EulerBasis
import P10_A264947.MellinRegroup

/-! Right pseudo-division of the compressed 54th-order Euler operator
by the 6th-order Euler base using only their original coefficient tables. -/
namespace P10_A264947.Type22.Ore
open Grid Mellin EulerAction P10_A264947.Kronecker OrePseudo Checks Finset

def frames : List (List (List ℤ)) :=
  (List.range 48).foldl (fun acc _ => acc ++ [thetaMul (acc.getLastD [])]) [baseTheta]

def frame (j k : ℕ) := (frames.getD j []).getD k []
def leadingRow := baseTheta.getD 6 []
def bits : ℕ := 7429

theorem frame_check : ∀ j : Fin 49,
    (frames.getD j.val [])=(thetaMul^[j.val] baseTheta) ∧
    (frames.getD j.val []).length=6+j.val+1 ∧ frame j.val (6+j.val)=leadingRow := by
  native_decide

def remainder := finish [] subProducts 6 leadingRow frame 49 operator22.differential

def numericRemainder := finish nilImage subImages 6 (image bits leadingRow)
  (fun j k => image bits (frame j k)) 49 (operator22.differential.map (image bits))

private def imageCheck (cs : List Image) (n b : ℕ) : Bool :=
  cs.length==n && cs.all (fun s => s.value==0 && decide (s.bound < 2^b))

def check : Bool := imageCheck numericRemainder 6 bits

private theorem imageCheck_at (cs : List Image) (n b : ℕ) (hc : imageCheck cs n b=true) (k : Fin n) :
    (cs.getD k.val nilImage).value=0 ∧ (cs.getD k.val nilImage).bound < 2^b := by
  obtain ⟨hn,ha⟩ := Bool.and_eq_true_iff.mp hc
  have hlen : cs.length=n := beq_iff_eq.mp hn
  have hk : k.val < cs.length := hlen ▸ k.isLt
  have hmem : cs.getD k.val nilImage ∈ cs := by
    simpa only [List.getD,List.getElem?_eq_getElem hk,Option.getD_some] using List.getElem_mem hk
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ha _ hmem)
  exact ⟨beq_iff_eq.mp h.1,of_decide_eq_true h.2⟩

theorem remainder_zero (hc : check=true) (k : Fin 6) : pIsZero (remainder.getD k.val [])=true := by
  have h := imageCheck_at numericRemainder 6 bits hc k
  have sound : rowMatches bits remainder numericRemainder :=
    finish_matches bits 6 49 leadingRow frame operator22.differential
      (operator22.differential.map (image bits)) (images_match bits operator22.differential)
  exact matches_zero (sound k.val) h.1 h.2

set_option maxRecDepth 8192 in
private theorem leading_ok : Type22Poles.safeBoth leadingRow=true := by decide

theorem leading_regular (t : ℂ) (ht : t≠0) (hg : ‖t‖≤1/1000 ∨ 1000≤‖t‖) :
    val t leadingRow ≠ 0 := by
  have e (p : List ℤ) : val t p=Type22Poles.horner p t := by
    induction p with
    | nil => rfl
    | cons c p ih => rw [val_cons,Type22Poles.horner,ih]
  rw [e]
  exact Type22Poles.nonzero _ _ ht hg leading_ok

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Horizontal exactness of the original Hermite operator implies exactness
of the actual 54th-order Euler operator after the checked pseudo-division. -/
theorem compressed_exact (hc : check=true) (P : ClosedPeriod K A) (φ : A)
    (hbase : Exact P (action P baseTheta φ))
    (hx : Function.Commute P.theta P.dx) (hy : Function.Commute P.theta P.dy)
    (hunit : IsUnit (val (P.t:A) leadingRow)) : operator22.exactOn P φ := by
  have zero : Exact P (applyRow P φ 6 remainder) := by
    refine ⟨0,0,?_⟩
    simp only [map_zero,add_zero,applyRow]
    apply sum_eq_zero
    intro j hj
    rw [val_zero _ (remainder_zero hc ⟨j,mem_range.mp hj⟩),zero_mul]
  have hframe (j : ℕ) (hj : j<49) : Exact P (∑ k ∈ range (6+j+1),
      val (P.t:A) (frame j k)*P.theta^[k] φ) := by
    obtain ⟨eq,len,_⟩ := frame_check ⟨j,hj⟩
    change Exact P (∑ k ∈ range (6+j+1), val (P.t:A) ((frames.getD j []).getD k [])*P.theta^[k] φ)
    rw [← len]
    change Exact P (action P (frames.getD j []) φ)
    rw [eq]
    have it (i : ℕ) : action P ((thetaMul^[i]) baseTheta) φ = P.theta^[i] (action P baseTheta φ) := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',theta_action,ih,Function.iterate_succ_apply']
    rw [it]
    exact exact_iter P _ hbase hx hy j
  have h := exact_of_remainder P φ 6 49 leadingRow frame operator22.differential hunit
    (fun j hj => (frame_check ⟨j,hj⟩).2.2) hframe zero
  apply operator22.exactOn_of_differential regroup22
  simp only [show operator22.kind=.euler from rfl,reduceCtorEq,if_false]
  let T (k : ℕ) := val (P.t:A) (operator22.differential.getD k []) * P.theta^[k] φ
  change Exact P (∑ k : Fin operator22.differential.length, T k.val)
  rw [Fin.sum_univ_eq_sum_range T]
  have len : operator22.differential.length=55 := by native_decide
  rw [len]
  exact h

end P10_A264947.Type22.Ore
