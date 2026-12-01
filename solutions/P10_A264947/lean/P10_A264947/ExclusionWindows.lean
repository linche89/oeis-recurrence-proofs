import P10_A264947.ExclusionCheck
import P10_A264947.Prefix52

namespace P10_A264947.Exclusion

open Finset Actual41

def term (k : ℕ) : K := Checks.terms65521[k]!

private def poly (cs : List K) (n : K) := cs.foldr (fun c s => c+n*s) 0

private theorem poly_cast (cs : List ℤ) (n : ℕ) :
    poly (cs.map (Int.castRingHom K)) n = (evalRow cs n : K) := by
  induction cs with
  | nil => simp [poly,evalRow]
  | cons c cs ih =>
    change (c : K)+(n:K)*poly (cs.map _) n = ((c+(n:ℤ)*evalRow cs n : ℤ):K)
    rw [ih]; push_cast; rfl

/-- Translating 42 coefficient lists once avoids repeating the large integer
reductions for every index. -/
private def reduced := Array.ofFn (fun j : Fin 42 => (rows.getD j.val []).map (Int.castRingHom K))

def ev (n : ℕ) (j : Fin 42) := poly (reduced[j.val]'(by simp [reduced])) n

theorem ev_cast (n : ℕ) (j : Fin 42) : ev n j = (evalRow (rows.getD j.val []) n : K) := by
  simp only [ev, reduced, Array.getElem_ofFn]
  exact poly_cast _ _

theorem start_values : ∀ k : Fin 42, (prefixCounts[k.val]! : K) = term k := by native_decide

theorem table_windows : ∀ i : Fin 1439,
    (∑ j : Fin 42, ev (i.val+1) j * term (i.val+1+j)) = 0 ∧ ev (i.val+1) 41 ≠ 0 := by
  native_decide


end P10_A264947.Exclusion
