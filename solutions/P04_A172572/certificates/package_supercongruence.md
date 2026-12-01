# A172572: proof of both Bala supercongruences

Date: 2026-11-28. This is a proof derived in this session, independently checked by another agent. It is not a claim of historical priority or external peer review.

## Theorem

Let a(N) count the 3N-by-6 binary matrices with row sums 2 and column sums N, and put a(0)=1. For every prime p and all integers n,r >= 1,

    a(n p^r) == a(n p^(r-1)) (mod p^(2r)).

In particular a(p) == 90 (mod p^2) for every prime p. Both statements were recorded as conjectures by Peter Bala on OEIS A172572, 2024-10-28:
https://oeis.org/A172572/internal

The conjectured order-three polynomial-coefficient recurrence is a separate statement and is NOT proved here.

## 1. An exact multinomial sum

Index the fifteen edges e={i,j} of the simple graph K6. A row of the matrix is precisely one edge. If k_e counts the rows of type e, its six column-sum conditions are

    sum_(e incident to v) k_e = N  for every vertex v.

Consequently sum_e k_e = 3N. Put M(k)=(sum_e k_e)! / product_e k_e!.
Ordering the row types gives exactly M(k) matrices. Therefore

    a(N) = sum_(k >= 0 with all six degrees N) M(k).                 (1)

Every sum in this proof is finite.

## 2. Two carries at each relevant p-adic level

Suppose q=p^j divides N, and let rho_e be the least nonnegative residue of k_e modulo q. Each residual vertex degree sum_(e incident to v) rho_e is a nonnegative multiple of q. Also S=sum_e rho_e is a multiple of q because sum_e k_e=3N.

If some rho_e is nonzero, then S >= 2q. To prove this, suppose instead S=q. Every residual vertex degree is at most S=q, so every nonzero one is exactly q. Their sum is 2S=2q, so exactly two vertices have nonzero residual degree. Every edge with positive residue must join these two vertices. Since K6 is simple, there is only one such edge. Its residue would have to equal q, contradicting rho_e<q.

Legendre's factorial valuation formula gives

    v_p M(k) = sum_(j>=1) [ floor((sum_e k_e)/p^j)
                           - sum_e floor(k_e/p^j) ].              (2)

Every summand is nonnegative. If N is divisible by p^t and
s=min_(k_e>0) v_p(k_e)<t, then for each j=s+1,...,t the bracket in (2) is S/p^j >= 2. Hence

    v_p M(k) >= 2 max(t-s,0).                                    (3)

This is the only graph-specific estimate needed below.

## 3. A factorial-unit scaling lemma

For an integer m>=0 write

    U_p(m) = product_(1<=j<=m, p does not divide j) j.

If b is a nonzero vector of nonnegative integers, B=sum_e b_e, then

    R_p(b) := M(p b)/M(b) = U_p(pB) / product_e U_p(p b_e).         (4)

The quotient is a p-adic unit rational number. We do not claim it is an ordinary integer.

Let s=min_(b_e>0) v_p(b_e), q=p^(s+1), and suppose q>2. Every p b_e and pB is a multiple of q. The units 1<=j<q pair as j and q-j with no fixed point, so

    sum_(1<=j<q, p does not divide j) 1/j == 0 (mod q)

in the ring of rationals with denominator coprime to p. For every integer h>=0,

    product_(1<=j<q, p does not divide j) (hq+j)
      == U_p(q) [1 + hq sum_j 1/j]
      == U_p(q) (mod q^2).

Terms involving at least two factors hq vanish modulo q^2. Multiplying consecutive blocks gives U_p(qa)==U_p(q)^a (mod q^2). In (4), the exponents cancel because B=sum b_e. Therefore

    R_p(b) == 1 (mod p^(2s+2)) whenever p^(s+1)>2.                (5)

No Jacobsthal or stronger supercongruence theorem is being assumed.

## 4. The prime 2, with an odd component

The only case excluded from (5) is p=2,s=0. Directly,

    U_2(2a) = 1*3*...*(2a-1) == (-1)^floor(a/2) (mod 4).

Thus, putting c1=floor(B/2)-sum_e floor(b_e/2),

    R_2(b) == (-1)^c1 (mod 4).                                   (6)

Here c1 is precisely the j=1 nonnegative carry in (2) for M(b).

If the six degrees of b are all n*2^(r-1), then (3) gives
v_2 M(b)>=2(r-1) when r>=2 and s=0. If c1 is even, (6) gives
v_2(R_2(b)-1)>=2, so v_2(M(2b)-M(b))>=2r.

If c1 is odd and r>=2, the residual-graph argument at q=2 gives c1>=2, hence c1>=3. The other r-2 relevant levels each contribute at least 2. Consequently
v_2 M(b)>=3+2(r-2)=2r-1. Every 2-adic unit is odd, so R_2(b)-1 has valuation at least 1. Again the difference has valuation at least 2r.

For r=1, even c1 still gives the required valuation 2 directly from (6); odd c1 gives v_2 M(b)>=c1>=1 and v_2(R_2(b)-1)>=1. Thus all possibilities are covered.

## 5. Finish the proof

Apply (1) with N=n p^r. Split its edge-multiplicity vectors into two groups.

* If not all components are divisible by p, then s=0 in (3), t=r, and M(k) is divisible by p^(2r).
* If k=p b, then b has all degrees n p^(r-1). For q=p^(s+1)>2, equations (3) and (5) give

      v_p(M(pb)-M(b))
        >= 2 max(r-1-s,0) + 2s+2
        >= 2r.

  The remaining p=2,s=0 case was proved in Section 4.

Dividing all components of the second group by p is a bijection onto the vectors in (1) for a(n p^(r-1)). Termwise congruence therefore proves the theorem.

Finally a(1)=15*3!=90: the three distinct row edges form a perfect matching of K6, of which there are 15, and can be ordered in six ways. Taking n=r=1 proves the prime congruence. QED.

## Reproduction and scope

verify_a172572.py counts from the row definition by a symmetry-reduced integer dynamic program. It reproduces the first ten OEIS values and checks every instance n p^r<=30. It also reproduces A172671's first terms using the additional row types with one entry 2.

Those finite checks are consistency checks only. The theorem for every n,p,r is proved by Sections 1-5, including p=2.

The same argument suggests a theorem for degree-sequence counts on simple graphs under appropriate divisibility conditions. That extension is not needed here and is not being substituted for the stated problem.
