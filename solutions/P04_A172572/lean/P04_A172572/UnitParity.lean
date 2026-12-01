import P04_A172572.UnitBlocks

namespace P04_A172572

open Finset

/-- For an even first carry the signs of the numerator and denominator unit
products agree modulo four. -/
theorem oddProd_ratio_even (b : Fin 15 → ℕ)
    (h : Even ((∑ e, b e) / 2 - ∑ e, b e / 2)) :
    oddProd (∑ e, b e) ≡ ∏ e, oddProd (b e) [ZMOD 4] := by
  have hle := sum_div_le b 2
  let k := (∑ e, b e) / 2 - ∑ e, b e / 2
  have hk : (-1 : ℤ) ^ k = 1 := h.neg_one_pow
  have hs : (∑ e, b e) / 2 = k + ∑ e, b e / 2 := Nat.sub_add_cancel hle |>.symm
  have hsign : (-1 : ℤ) ^ ((∑ e, b e) / 2) = ∏ e, (-1 : ℤ) ^ (b e / 2) := by
    rw [hs, pow_add, hk, one_mul, ← Finset.prod_pow_eq_pow_sum]
  calc
    _ ≡ (-1 : ℤ) ^ ((∑ e, b e) / 2) [ZMOD 4] := oddProd_mod_four _
    _ = _ := hsign
    _ ≡ ∏ e, oddProd (b e) [ZMOD 4] := Int.ModEq.prod fun e _ => (oddProd_mod_four _).symm

theorem unit_ratio_two_even (b : Fin 15 → ℕ)
    (h : Even ((∑ e, b e) / 2 - ∑ e, b e / 2)) :
    U 2 (2 * ∑ e, b e) ≡ ∏ e, U 2 (2 * b e) [MOD 4] := by
  apply Int.natCast_modEq_iff.mp
  simpa only [Nat.cast_prod, U_two_eq_oddProd, Nat.cast_ofNat] using oddProd_ratio_even b h

end P04_A172572
