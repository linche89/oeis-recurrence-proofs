import P10_A264947.EulerAction

/-! Reduction of Euler jets modulo an equation of order d. Splitting the
leading coefficient into G*S retains just one factor G in all denominators. -/

namespace P10_A264947.CompactEuler
open Finset
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def previous (a : ℕ → F) (i : ℕ) : F := if i=0 then 0 else a (i-1)

def rowSum (d : ℕ) (a J : ℕ → F) : F := ∑ i ∈ range d, a i*J i

/-- At row n=1 the jet is of order d. At row T it is of order d+T−1. -/
structure Data (D : Derivation K F F) (d T : ℕ) (G S : F) (L Q : ℕ → F)
    (N R : ℕ → ℕ → F) : Prop where
  degree_pos : 0<d
  count_pos : 0<T
  leading : L d=G*S
  startN : ∀ i<d, N 1 i = -L i
  startR : ∀ i<d, R 1 i = G*S*Q i+Q d*N 1 i
  nextN : ∀ n, 1 ≤ n → n<T → ∀ i<d,
    G*N (n+1) i = G*S*(D (N n i)+previous (N n) i) -
      (S*D G+(n:F)*G*D S)*N n i - L i*N n (d-1)
  nextR : ∀ n, 1 ≤ n → n<T → ∀ i<d, R (n+1) i=S*R n i+Q (d+n)*N (n+1) i
  finish : ∀ i<d, R T i=0

def jet (D : Derivation K F F) (φ : F) (i : ℕ) : F := D^[i] φ

theorem derivative_jet (D : Derivation K F F) (φ : F) (i : ℕ) :
    D (jet D φ i) = jet D φ (i+1) := (Function.iterate_succ_apply' D i φ).symm

private theorem shifted (d : ℕ) (hd : 0<d) (a J : ℕ → F) :
    (∑ i ∈ range d,a i*J (i+1)) = rowSum d (previous a) J + a (d-1)*J d := by
  obtain ⟨m,rfl⟩ : ∃ m, d=m+1 := ⟨d-1,by omega⟩
  rw [sum_range_succ,rowSum,sum_range_succ']
  simp [previous]

theorem derivative_rowSum (D : Derivation K F F) (φ : F) (d : ℕ) (hd : 0<d) (a : ℕ → F) :
    D (rowSum d a (jet D φ)) =
      rowSum d (fun i => D (a i)+previous a i) (jet D φ) + a (d-1)*jet D φ d := by
  let J := jet D φ
  have product (i : ℕ) : D (a i*J i) = D (a i)*J i + a i*J (i+1) := by
    rw [Derivation.leibniz]
    change a i * D (jet D φ i) + (J i)* D (a i) = _
    rw [derivative_jet]
    ring
  change D (∑ i∈range d,a i*J i) = _
  rw [map_sum]
  simp only [product,sum_add_distrib,shifted d hd a J]
  change _ = rowSum d (fun i => D (a i)+previous a i) J + _
  simp only [rowSum,add_mul,sum_add_distrib]
  ring

/-- The cleared residual of the (d+n−1)-st Euler jet. -/
def jetError (d n : ℕ) (G S : F) (N : ℕ → ℕ → F) (J : ℕ → F) : F :=
  G*S^n*J (d+n-1)-rowSum d (N n) J

/-- The cleared residual of the compact operator truncated after jet d+n−1. -/
def partialError (d n : ℕ) (G S : F) (Q : ℕ → F) (R : ℕ → ℕ → F) (J : ℕ → F) : F :=
  G*S^n*rowSum (d+n) Q J-rowSum d (R n) J

private theorem denominator_diff (D : Derivation K F F) (G S : F) (n : ℕ) :
    G*S*D (G*S^n)=(S*D G+(n:F)*G*D S)*(G*S^n) := by
  cases n with
  | zero => simp; ring
  | succ n =>
    rw [Derivation.leibniz,Derivation.leibniz_pow]
    simp only [smul_eq_mul,Nat.succ_sub_one,pow_succ,Nat.cast_succ]
    ring

theorem Data.initial_jet {D : Derivation K F F} {d T G S L Q N R}
    (data : Data D d T G S L Q N R) (J : ℕ → F) :
    jetError d 1 G S N J = rowSum (d+1) L J := by
  have sumNeg : rowSum d (N 1) J = -rowSum d L J := by
    unfold rowSum
    rw [←sum_neg_distrib]
    exact sum_congr rfl (fun i hi => by rw [data.startN i (mem_range.mp hi),neg_mul])
  rw [jetError,sumNeg]
  simp only [pow_one,Nat.add_sub_cancel,sub_neg_eq_add,rowSum,sum_range_succ,data.leading]
  ring

theorem Data.jet_step {D : Derivation K F F} {d T G S L Q N R} (data : Data D d T G S L Q N R)
    (φ : F) (n : ℕ) (hn : 1 ≤ n) (hT : n<T) :
    G*jetError d (n+1) G S N (jet D φ) =
      G*S*D (jetError d n G S N (jet D φ)) -
      (S*D G+(n:F)*G*D S)*jetError d n G S N (jet D φ) +
      N n (d-1)*rowSum (d+1) L (jet D φ) := by
  let J := jet D φ
  let A := S*D G+(n:F)*G*D S
  have col : G*rowSum d (N (n+1)) J =
      G*S*rowSum d (fun i => D (N n i)+previous (N n) i) J -
      A*rowSum d (N n) J - N n (d-1)*rowSum d L J := by
    simp only [rowSum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have eqn := data.nextN n hn hT i (mem_range.mp hi)
    dsimp only [A]
    linear_combination J i * eqn
  have sumL : rowSum (d+1) L J = rowSum d L J + G*S*J d := by simp [rowSum,sum_range_succ,data.leading]
  have ds := denominator_diff D G S n
  have dprod : D (G*S^n*J (d+n-1)) =
      D (G*S^n)*J (d+n-1)+(G*S^n)*J ((d+n-1)+1) := by
    rw [Derivation.leibniz]
    change (G*S^n)*D (jet D φ (d+n-1)) + J (d+n-1)*D (G*S^n) = _
    rw [derivative_jet]
    ring
  change G*(G*S^(n+1)*J (d+(n+1)-1)-rowSum d (N (n+1)) J) =
      G*S*D (G*S^n*J (d+n-1)-rowSum d (N n) J) - A*(G*S^n*J (d+n-1)-rowSum d (N n) J) +
      N n (d-1)*rowSum (d+1) L J
  rw [mul_sub,col,map_sub,dprod,derivative_rowSum D φ d data.degree_pos,sumL,pow_succ]
  change _ = G*S*(D (G*S^n)*J (d+n-1)+(G*S^n)*J (d+n-1+1) -
      (rowSum d (fun i => D (N n i)+previous (N n) i) J + N n (d-1)*J d)) -
      A*(G*S^n*J (d+n-1)-rowSum d (N n) J) + N n (d-1)*(rowSum d L J+G*S*J d)
  rw [show d+(n+1)-1=d+n-1+1 by omega]
  dsimp only [A]
  linear_combination -(J (d+n-1))*ds

end P10_A264947.CompactEuler
