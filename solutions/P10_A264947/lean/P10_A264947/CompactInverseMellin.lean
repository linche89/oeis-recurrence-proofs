import P10_A264947.CompactEulerInputs
import P10_A264947.EulerAction

/-! Invert the Horner translation in the two compact order-20 recurrences.
The degree in theta can reach 249. The proof operates on a general row and
uses its coefficients once, without constructing powers of translated polynomials. -/
namespace P10_A264947.CompactEuler
open Checks Mellin EulerAction Finset

private theorem padd_length (a b : List ℤ) : (padd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [padd]
  | cons c a ih =>
    cases b with
    | nil => simp [padd]
    | cons d b => simp [padd,ih]

theorem translate_val {R : Type*} [CommRing R] (x : R) (c : ℤ) (p : List ℤ) :
    val x (translate c p) = val (x+(c:R)) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change val x (padd [a] (padd (pscale c (translate c p)) (0::translate c p))) = _
    rw [val_add,val_add,val_scale,val_cons,ih,val_cons,val_nil,val_cons]
    simp only [ih]
    simp
    ring

theorem translate_length (c : ℤ) (p : List ℤ) : (translate c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change (padd [a] (padd (pscale c (translate c p)) (0::translate c p))).length = p.length+1
    simp only [padd_length,pscale,List.length_map,List.length_cons,List.length_nil,ih]
    omega

private def translated (rows : List (List ℤ)) := rows.mapIdx fun j p => translate (-(j:ℤ)) p

private def weights (rows : List (List ℤ)) (j k : ℕ) := (translate (-(j:ℤ)) (rows.getD j [])).getD k 0

private theorem row_at (deg : ℕ) (rows : List (List ℤ)) (k : Fin (deg+1)) :
    (inverseMellin deg rows).getD k.val [] = (translated rows).reverse.map (fun p => p.getD k.val 0) := by
  rw [List.getD_eq_getElem _ _ (by simp [inverseMellin]; omega)]
  simp [inverseMellin,translated]

private theorem weight_at (d : ℕ) (rows : List (List ℤ)) (shape : rows.length=d+1)
    (k : ℕ) (j : Fin (d+1)) :
    ((translated rows).reverse.map (fun p => p.getD k 0)).getD (d-j.val) 0 = weights rows j.val k := by
  have hj : j.val<rows.length := by omega
  have hi : d-j.val < ((translated rows).reverse.map (fun p => p.getD k 0)).length := by
    simp only [List.length_map,List.length_reverse,translated,List.length_mapIdx,shape]
    omega
  rw [List.getD_eq_getElem _ _ hi]
  simp only [List.getElem_map,List.getElem_reverse,translated,List.length_mapIdx,List.getElem_mapIdx]
  have hidx : rows.length-1-(d-j.val)=j.val := by omega
  simp only [hidx,weights,List.getD_eq_getElem _ _ hj]

private theorem column {R : Type*} [CommRing R] (x : R) (deg d : ℕ) (rows : List (List ℤ))
    (shape : rows.length=d+1) (k : Fin (deg+1)) :
    val x ((inverseMellin deg rows).getD k.val []) =
      ∑ j : Fin (d+1), (weights rows j.val k.val:R)*x^(d-j.val) := by
  rw [row_at, val_range, List.length_map,List.length_reverse]
  have hl : (translated rows).length=d+1 := by simp [translated,shape]
  rw [hl, ← sum_range_reflect _ (d+1),← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simpa only [Nat.add_one_sub_one] using congrArg (fun i : ℤ => (i:R)*x^(d-j.val)) (weight_at d rows shape k.val j)

private theorem translated_coefficients {K : Type*} [Field K] [CharZero K]
    (rows : List (List ℤ)) (n j deg : ℕ) (hd : (rows.getD j []).length ≤ deg+1) :
    (∑ k : Fin (deg+1), (weights rows j k.val : K)*((n:K)+j)^k.val) =
      (Actual41.evalRow (rows.getD j []) n : K) := by
  let p := rows.getD j []
  let q := translate (-(j:ℤ)) p
  let x := (n:K)+j
  have hq : q.length≤deg+1 := (translate_length _ _).le.trans hd
  change (∑ k : Fin (deg+1), (q.getD k.val 0:K)*x^k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => (q.getD i 0:K)*x^i)]
  rw [sum_padded _ _ _ hq (fun i hi => by rw [List.getD_eq_default _ _ hi]; simp),← val_range]
  change val x (translate (-(j:ℤ)) p) = _
  rw [translate_val]
  have hx : x+((-(j:ℤ):ℤ):K)=n := by dsimp [x]; push_cast; ring
  rw [hx]
  change val (n:K) p = (Actual41.evalRow p n : K)
  induction p with
  | nil => simp [Actual41.evalRow,EulerAction.val]
  | cons c p ih => simp only [val_cons,Actual41.evalRow,List.foldr_cons,Int.cast_add,Int.cast_mul,Int.cast_natCast]; rw [ih]; rfl

theorem inverseMellin_moment {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    (P : ClosedPeriod K A) (φ : A) (rows : List (List ℤ)) (deg d : ℕ) (shape : rows.length=d+1)
    (bound : ∀ j : Fin (d+1), (rows.getD j.val []).length≤deg+1)
    (he : Exact P (action P (inverseMellin deg rows) φ)) (n : ℕ) :
    ∑ j : Fin (d+1), (Actual41.evalRow (rows.getD j.val []) n:K) * moment P (n+j.val) φ = 0 := by
  obtain ⟨a,b,ha⟩ := he
  have hh : (inverseMellin deg rows).length=deg+1 := by simp [inverseMellin]
  rw [action,hh,← Fin.sum_univ_eq_sum_range] at ha
  simp only [column (P.t:A) deg d rows shape,sum_mul] at ha
  rw [sum_comm] at ha
  have hx := theta_recurrence P (fun (j : Fin (d+1)) (k : Fin (deg+1)) => weights rows j.val k.val)
    φ a b (by simpa only [zpow_natCast,Units.val_pow_eq_pow_val,mul_assoc] using ha) n
  have row (j : Fin (d+1)) := translated_coefficients (K:=K) rows n j.val deg (bound j)
  simpa only [row] using hx

private theorem shape211 : Actual41.compact211.length=21 ∧
    ∀ j : Fin 21, (Actual41.compact211.getD j.val []).length≤147 := by native_decide
private theorem shape31 : Actual41.compact31.length=21 ∧
    ∀ j : Fin 21, (Actual41.compact31.getD j.val []).length≤250 := by native_decide

theorem compact211_moment {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    (P : ClosedPeriod K A) (φ : A) (h : Exact P (action P target211 φ)) (n : ℕ) :
    ∑ j : Fin 21, (Actual41.evalRow (Actual41.compact211.getD j.val []) n : K)*moment P (n+j.val) φ=0 :=
  inverseMellin_moment P φ _ 146 20 shape211.1 shape211.2 h n

theorem compact31_moment {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    (P : ClosedPeriod K A) (φ : A) (h : Exact P (action P target31 φ)) (n : ℕ) :
    ∑ j : Fin 21, (Actual41.evalRow (Actual41.compact31.getD j.val []) n : K)*moment P (n+j.val) φ=0 :=
  inverseMellin_moment P φ _ 249 20 shape31.1 shape31.2 h n

private theorem positive_of_moments {A : Type*} [CommRing A] [Algebra ℂ A]
    (P : ClosedPeriod ℂ A) (φ : A) (rows : List (List ℤ)) (shape : rows.length=21)
    (moments : ∀ n : ℕ, ∑ j : Fin 21, (Actual41.evalRow (rows.getD j.val []) n : ℂ)*
      moment P (n+j.val) φ=0) (u : ℕ → ℂ) (agrees : ∀ n, 1≤n → u n=moment P n φ) :
    Mellin.PositiveRec rows u := by
  intro n hn
  rw [shape, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => (Actual41.evalRow (rows.getD j []) n : ℚ) • u (n+j))]
  rw [← moments n]
  apply sum_congr rfl
  intro j _
  rw [agrees _ (by omega)]
  simp [Algebra.smul_def]

theorem compact211_positive {A : Type*} [CommRing A] [Algebra ℂ A] (P : ClosedPeriod ℂ A)
    (φ : A) (h : Exact P (action P target211 φ)) (u : ℕ → ℂ) (agrees : ∀ n, 1≤n → u n=moment P n φ) :
    Mellin.PositiveRec Actual41.compact211 u :=
  positive_of_moments P φ _ shape211.1 (compact211_moment P φ h) u agrees

theorem compact31_positive {A : Type*} [CommRing A] [Algebra ℂ A] (P : ClosedPeriod ℂ A)
    (φ : A) (h : Exact P (action P target31 φ)) (u : ℕ → ℂ) (agrees : ∀ n, 1≤n → u n=moment P n φ) :
    Mellin.PositiveRec Actual41.compact31 u :=
  positive_of_moments P φ _ shape31.1 (compact31_moment P φ h) u agrees

theorem compact211_satisfies {A : Type*} [CommRing A] [Algebra ℂ A] (P : ClosedPeriod ℂ A)
    (φ : A) (h : Exact P (action P target211 φ)) (u : ℕ → ℂ) (agrees : ∀ n, 1≤n → u n=moment P n φ) :
    Actual41.SatisfiesComplex Actual41.compact211 u :=
  fun n hn => compact211_positive P φ h u agrees n (by omega)

theorem compact31_satisfies {A : Type*} [CommRing A] [Algebra ℂ A] (P : ClosedPeriod ℂ A)
    (φ : A) (h : Exact P (action P target31 φ)) (u : ℕ → ℂ) (agrees : ∀ n, 1≤n → u n=moment P n φ) :
    Actual41.SatisfiesComplex Actual41.compact31 u :=
  fun n hn => compact31_positive P φ h u agrees n (by omega)

private theorem scaled_positive (rows : List (List ℤ)) (f g : ℕ → ℂ) (C : ℂ)
    (hf : Mellin.PositiveRec rows f) (h : ∀ n, 1≤n → g n=C*f n) : Mellin.PositiveRec rows g := by
  intro n hn
  calc
    _ = ∑ j ∈ range rows.length, C*((Actual41.evalRow (rows.getD j []) n:ℚ) • f (n+j)) := by
      apply sum_congr rfl
      intro j _
      rw [h _ (by omega)]
      simp only [Algebra.smul_def]
      ring
    _ = 0 := by rw [← mul_sum,hf n hn,mul_zero]

theorem compact211_scaled_satisfies {A : Type*} [CommRing A] [Algebra ℂ A] (P : ClosedPeriod ℂ A)
    (φ : A) (h : Exact P (action P target211 φ)) (C : ℂ) (u : ℕ → ℂ)
    (agrees : ∀ n, 1≤n → u n=C*moment P n φ) : Actual41.SatisfiesComplex Actual41.compact211 u :=
  fun n hn => scaled_positive _ _ _ C (compact211_positive P φ h _ (fun _ _ => rfl)) agrees n (by omega)

theorem compact31_scaled_satisfies {A : Type*} [CommRing A] [Algebra ℂ A] (P : ClosedPeriod ℂ A)
    (φ : A) (h : Exact P (action P target31 φ)) (C : ℂ) (u : ℕ → ℂ)
    (agrees : ∀ n, 1≤n → u n=C*moment P n φ) : Actual41.SatisfiesComplex Actual41.compact31 u :=
  fun n hn => scaled_positive _ _ _ C (compact31_positive P φ h _ (fun _ _ => rfl)) agrees n (by omega)

end P10_A264947.CompactEuler
