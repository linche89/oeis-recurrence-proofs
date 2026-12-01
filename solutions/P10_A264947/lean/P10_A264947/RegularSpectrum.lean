import P10_A264947.SimpleRoots
import P10_A264947.RegularCoefficients
import P10_A264947.RowSpectrum

/-!
# Regular spectral components on the normalized torus

All arithmetic takes place in a four-dimensional coefficient vector: a vector
stores the coefficients of a cubic modulo the quartic satisfied by the roots.
The cubic coefficient of p′ times a remainder is the sum of its four root
evaluations. Newton power sums then give the five multiplicity classes. This
constructs globally continuous weights on the locus where the discriminant is
nonzero, without selecting or ordering roots as the weights vary.
-/

namespace P10_A264947.RegularSpectrum
open RowSpectrum Finset

variable {K : Type*} [Field K]
private abbrev Vec (K : Type*) := Fin 4 → K

private def value (v : Vec K) (u : K) : K := v 0+v 1*u+v 2*u^2+v 3*u^3

/-- Multiply a cubic by u, reducing u⁴ = e u² + 2 f u + 3. -/
private def advance (e f : K) (v : Vec K) : Vec K :=
  ![3*v 3,v 0+2*f*v 3,v 1+e*v 3,v 2]

private def multiply (e f : K) (v z : Vec K) : Vec K := fun i =>
  v 0*z i+v 1*advance e f z i+v 2*advance e f (advance e f z) i+
    v 3*advance e f (advance e f (advance e f z)) i

private def derivVec (e f : K) : Vec K := ![-2*f,-2*e,0,4]
private def numerVec (a e f : K) : Vec K := ![4,3*f,2*e,a]
private def bezVec (e f : K) : Vec K := ![
  -8*e^3*f-288*e*f+216*f^3, -8*e^4-144*e^2+168*e*f^2-576,
  -8*e^2*f+288*f, 8*e^3+96*e-144*f^2]

private def modeVec (w : Fin 4 → K) : ℕ → Vec K
  | 0 => let e := e2 w; let f := e3 w
         fun i => multiply e f (numerVec (e1 w) e f) (bezVec e f) i / disc e f
  | n+1 => advance (e2 w) (e3 w) (modeVec w n)

private def vecPow (e f : K) (z : Vec K) : ℕ → Vec K
  | 0 => ![1,0,0,0]
  | k+1 => multiply e f (vecPow e f z k) z

private def powerSum (w : Fin 4 → K) (n k : ℕ) : K :=
  let e := e2 w; let f := e3 w
  multiply e f (vecPow e f (modeVec w n) k) (derivVec e f) 3

/-- Four marked root powers are grouped into the five symmetric multiplicity
classes. The expressions use arithmetic in the cubic remainder basis and
inversion of the quartic discriminant, so no choice of a root ordering is needed. -/
def parts (w : Fin 4 → K) (n : ℕ) : Fin 5 → K :=
  let p := powerSum w n
  ![p 4, 4*(p 1*p 3-p 4), 3*(p 2^2-p 4),
    6*(p 1^2*p 2-p 2^2-2*p 1*p 3+2*p 4),
    p 1^4-6*p 1^2*p 2+3*p 2^2+8*p 1*p 3-6*p 4]

private lemma value_advance (e f u : K) (h : u^4=e*u^2+2*f*u+3) (v : Vec K) :
    value (advance e f v) u = value v u * u := by
  simp [value,advance]
  linear_combination (norm := ring_nf!) -(v 3)*h

private lemma value_mul (e f u : K) (h : u^4=e*u^2+2*f*u+3) (v z : Vec K) :
    value (multiply e f v z) u = value v u * value z u := by
  have hh0 := value_advance e f u h z
  have hh1 := value_advance e f u h (advance e f z)
  have hh2 := value_advance e f u h (advance e f (advance e f z))
  unfold multiply value at *
  linear_combination (norm := ring_nf!) (v 1+v 2*u+v 3*u^2)*hh0+(v 2+v 3*u)*hh1+v 3*hh2

private lemma value_bez (e f u : K) : value (bezVec e f) u = bez e f u := by
  simp [value,bezVec,bez]
  ring!

private lemma value_div (v : Vec K) (d u : K) :
    value (fun i => v i/d) u = value v u/d := by unfold value; ring

private lemma value_pow (e f u : K) (h : u^4=e*u^2+2*f*u+3) (z : Vec K) (k : ℕ) :
    value (vecPow e f z k) u = (value z u)^k := by
  induction k with
  | zero => simp [vecPow,value]
  | succ k ih => rw [vecPow, value_mul e f u h, ih, pow_succ]

private lemma value_mode (w l : Fin 4 → K) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w) (hn : e4 w=1)
    (hd : disc (e2 w) (e3 w) ≠ 0) (i : Fin 4) (n : ℕ) :
    value (modeVec w n) (l i) = modes w l i * l i^n := by
  have h := hr i
  rw [hn, mul_one] at h
  induction n with
  | zero =>
    have hb := bezout_root _ _ _ h
    rw [← rootDen_derivative w l hl hr i] at hb
    have hden : rootDen l i ≠ 0 := by intro hh; exact hd (hb.symm.trans (by rw [hh,mul_zero]))
    rw [modeVec, value_div, value_mul _ _ _ h, value_bez, modes, hn]
    simp only [value, numerVec, pow_zero, mul_one]
    change (4+3*e3 w*l i+2*e2 w*l i^2+e1 w*l i^3)*bez (e2 w) (e3 w) (l i) / disc (e2 w) (e3 w) = _
    field_simp [hd,hden]
    linear_combination (norm := ring_nf!) (4+3*e3 w*l i+2*e2 w*l i^2+e1 w*l i^3)*hb
  | succ n ih => rw [modeVec,value_advance _ _ _ h,ih,pow_succ]; ring

private lemma powerSum_eq (w l : Fin 4 → K) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w) (hn : e4 w=1)
    (hd : disc (e2 w) (e3 w) ≠ 0) (n k : ℕ) :
    powerSum w n k = ∑ i, (modes w l i*l i^n)^k := by
  let v := multiply (e2 w) (e3 w) (vecPow (e2 w) (e3 w) (modeVec w n) k) (derivVec (e2 w) (e3 w))
  change v 3 = _
  rw [← cubic_residue l hl v]
  apply sum_congr rfl
  intro i _
  have h := hr i
  rw [hn,mul_one] at h
  change value v (l i) / rootDen l i = _
  dsimp only [v]
  rw [value_mul _ _ _ h, value_pow _ _ _ h, value_mode w l hl hr hn hd]
  have hD : value (derivVec (e2 w) (e3 w)) (l i) = rootDen l i := by
    rw [rootDen_derivative w l hl hr]
    simp [value,derivVec]
    ring!
  have hden : rootDen l i ≠ 0 := by
    intro hh
    have he := bezout_root _ _ _ h
    rw [← rootDen_derivative w l hl hr i, hh, mul_zero] at he
    exact hd he.symm
  rw [hD, mul_div_cancel_right₀ _ hden]

/-- The root-free functions agree with the multinomial grouping on the simple-root locus. -/
theorem parts_eq (w l : Fin 4 → K) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w) (hn : e4 w=1)
    (hd : disc (e2 w) (e3 w) ≠ 0) (n : ℕ) :
    parts w n = fourthParts (fun i => modes w l i*l i^n) := by
  let z := fun i => modes w l i*l i^n
  have hs (k : ℕ) : powerSum w n k=∑i,z i^k := powerSum_eq w l hl hr hn hd n k
  change parts w n = fourthParts z
  funext j
  fin_cases j <;> simp +decide [parts,hs,fourthParts,Fin.sum_univ_four,Fin.prod_univ_four] <;> ring! <;> simp

theorem sum_parts (w : Fin 4 → ℂ) (n : ℕ) (hn : e4 w=1) (hd : disc (e2 w) (e3 w) ≠ 0) :
    evaluate w (rowPolynomial (n+1)^4) = ∑ j, parts w n j := by
  obtain ⟨l, hl, hr⟩ := exists_simple_roots (e2 w) (e3 w) hd
  have hr' : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w := by simpa only [hn,mul_one] using hr
  rw [parts_eq w l hl hr' hn hd, row_fourth_spectral w l hl hr']

theorem last_parts (w : Fin 4 → ℂ) (n : ℕ) (hn : e4 w=1) (hd : disc (e2 w) (e3 w) ≠ 0) :
    parts w n 4 = parts w 0 4 * (-3)^n := by
  obtain ⟨l, hl, hr⟩ := exists_simple_roots (e2 w) (e3 w) hd
  have hr' : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w := by simpa only [hn,mul_one] using hr
  rw [parts_eq w l hl hr' hn hd,parts_eq w l hl hr' hn hd,type1111 w l hl hr' hn,type1111 w l hl hr' hn]
  simp


section Continuity

variable {X : Type*} [TopologicalSpace X] {x : X}

private lemma advance_cont (e f : X → ℂ) (v : X → Vec ℂ) (he : ContinuousAt e x) (hf : ContinuousAt f x)
    (hv : ∀ i, ContinuousAt (fun y => v y i) x) (i : Fin 4) :
    ContinuousAt (fun y => advance (e y) (f y) (v y) i) x := by
  fin_cases i <;> dsimp [advance] <;> fun_prop

private lemma multiply_cont (e f : X → ℂ) (v z : X → Vec ℂ) (he : ContinuousAt e x) (hf : ContinuousAt f x)
    (hv : ∀ i, ContinuousAt (fun y => v y i) x) (hz : ∀ i, ContinuousAt (fun y => z y i) x) (i : Fin 4) :
    ContinuousAt (fun y => multiply (e y) (f y) (v y) (z y) i) x := by
  have h1 := advance_cont e f z he hf hz
  have h2 := advance_cont e f _ he hf h1
  have h3 := advance_cont e f _ he hf h2
  exact ((((hv 0).mul (hz i)).add ((hv 1).mul (h1 i))).add ((hv 2).mul (h2 i))).add ((hv 3).mul (h3 i))

private lemma contE1 (w : Vec ℂ) : ContinuousAt e1 w := by
  change ContinuousAt (fun w : Vec ℂ => w 0+w 1+w 2+w 3) w
  fun_prop
private lemma contE2 (w : Vec ℂ) : ContinuousAt e2 w := by unfold e2; fun_prop
private lemma contE3 (w : Vec ℂ) : ContinuousAt e3 w := by unfold e3; fun_prop

private lemma contMode (w : Vec ℂ) (hd : disc (e2 w) (e3 w) ≠ 0) (n : ℕ) (i : Fin 4) :
    ContinuousAt (fun z => modeVec z n i) w := by
  have h1 := contE1 w
  have h2 := contE2 w
  have h3 := contE3 w
  induction n generalizing i with
  | zero =>
    have hv (j : Fin 4) : ContinuousAt (fun z : Vec ℂ => numerVec (e1 z) (e2 z) (e3 z) j) w := by
      fin_cases j <;> dsimp [numerVec] <;> fun_prop
    have hz (j : Fin 4) : ContinuousAt (fun z : Vec ℂ => bezVec (e2 z) (e3 z) j) w := by
      fin_cases j <;> dsimp [bezVec] <;> fun_prop
    have hD : ContinuousAt (fun z : Vec ℂ => disc (e2 z) (e3 z)) w := by unfold disc; fun_prop
    exact (multiply_cont _ _ _ _ h2 h3 hv hz i).div hD hd
  | succ n ih => exact advance_cont _ _ _ h2 h3 ih i

private lemma contPower (w : Vec ℂ) (hd : disc (e2 w) (e3 w) ≠ 0) (n k : ℕ) (i : Fin 4) :
    ContinuousAt (fun z => vecPow (e2 z) (e3 z) (modeVec z n) k i) w := by
  induction k generalizing i with
  | zero => exact continuousAt_const
  | succ k ih => exact multiply_cont _ _ _ _ (contE2 w) (contE3 w) ih (contMode w hd n) i

private lemma contSum (w : Vec ℂ) (hd : disc (e2 w) (e3 w) ≠ 0) (n k : ℕ) :
    ContinuousAt (fun z => powerSum z n k) w := by
  have h2 := contE2 w
  have h3 := contE3 w
  have h (j : Fin 4) : ContinuousAt (fun z : Vec ℂ => derivVec (e2 z) (e3 z) j) w := by
    fin_cases j <;> dsimp [derivVec] <;> fun_prop
  exact multiply_cont _ _ _ _ h2 h3 (contPower w hd n k) h 3

/-- Each component varies continuously with the weights on the regular locus. -/
theorem continuousAt_parts (w : Fin 4 → ℂ) (hd : disc (e2 w) (e3 w) ≠ 0) (n : ℕ) (j : Fin 5) :
    ContinuousAt (fun z => parts z n j) w := by
  have h := contSum w hd n
  fin_cases j <;> dsimp [parts] <;> fun_prop

end Continuity

end P10_A264947.RegularSpectrum
