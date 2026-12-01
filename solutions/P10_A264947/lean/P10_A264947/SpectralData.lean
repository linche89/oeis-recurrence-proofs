import P10_A264947.PairFrame
import P10_A264947.Checks
import P10_A264947.OreCertificate

namespace P10_A264947.Actual41

def compact31 : List (List ℤ) := parseTable (a264947_archive% "compact31")
def compact211 : List (List ℤ) := parseTable (a264947_archive% "compact211")

/-- Values reused between consecutive interpolation arguments. -/
def sampleTable (s limit : ℕ) (op : List (List ℤ)) : Vector (Vector ℤ (s+1)) limit :=
  Vector.ofFn fun n : Fin limit => Vector.ofFn fun k : Fin (s+1) => evalRow (op.getD k []) n

def sampleValue {s limit : ℕ} (op : List (List ℤ)) (tab : Vector (Vector ℤ (s+1)) limit)
    (n j k : ℕ) : ℤ :=
  if h : k ≤ s then
    if h' : n+j < limit then tab[n+j][k] else evalRow (op.getD k []) (n+j)
  else 0

theorem factor_of_cache (s t d e limit : ℕ) (A K : List (List ℤ))
    (tab : Vector (Vector ℤ (s+1)) limit) (ht : tab = sampleTable s limit K)
    (ha : ∀ i : Fin (s+t), (A.getD i []).length ≤ d+1)
    (hk : ∀ i : Fin (s+1), (K.getD i []).length ≤ e+1)
    (hs : ∀ n : Fin (d+t*e+1),
      Ore.remainder s (sampleValue K tab n) t (Ore.integerRows (s+t) A n) = Vector.replicate s 0) :
    Ore.remainder s (Ore.formalKernel s K) t (Ore.formalRows (s+t) A) = Vector.replicate s 0 := by
  apply Ore.formal_certificate s t d e A K ha hk
  intro n
  have hfun : sampleValue K tab n = Ore.integerKernel s K n := by
    funext j k
    simp only [ht, sampleValue, Ore.integerKernel]
    split <;> simp [sampleTable]
  simpa only [hfun] using hs n

end P10_A264947.Actual41
