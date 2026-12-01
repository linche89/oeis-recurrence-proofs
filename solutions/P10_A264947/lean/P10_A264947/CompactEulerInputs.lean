import P10_A264947.SpectralData
import P10_A264947.MellinOperators

namespace P10_A264947.CompactEuler
open Checks

/-- First two rows store the apparent and complementary factors of the
leading polynomial. The remaining rows are in ascending Euler order. -/
private def input211 := Actual41.parseTable (include_str "../../certificates/compact_euler_211.csv")
private def input31 := Actual41.parseTable (include_str "../../certificates/compact_euler_31.csv")
def G211 := input211.getD 0 []
def S211 := input211.getD 1 []
def base211 := input211.drop 2
def G31 := input31.getD 0 []
def S31 := input31.getD 1 []
def base31 := input31.drop 2

/-- Horner translation by a constant, in ascending polynomial degree. -/
def translate (c : ℤ) (p : List ℤ) : List ℤ :=
  p.foldr (fun a q => padd [a] (padd (pscale c q) (0::q))) []

/-- The power of t is the reversed forward shift. Its Euler coefficient
polynomial is p_j(theta-j), as required by the Mellin convention. -/
def inverseMellin (deg : ℕ) (rows : List (List ℤ)) : List (List ℤ) :=
  let cols := (rows.mapIdx (fun j p => translate (-(j:ℤ)) p)).reverse
  (List.range (deg+1)).map (fun i => cols.map (fun p => p.getD i 0))

def target211 := inverseMellin 146 Actual41.compact211
def target31 := inverseMellin 249 Actual41.compact31

theorem dimensions211 : base211.length = 10 ∧ (Actual41.compact211.map List.length).max? = some 147 := by native_decide
theorem dimensions31 : base31.length = 17 ∧ (Actual41.compact31.map List.length).max? = some 250 := by native_decide

end P10_A264947.CompactEuler
