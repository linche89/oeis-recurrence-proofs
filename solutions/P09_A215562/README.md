# #9: OEIS A215562, a single-sum formula and an order-7 recurrence

**Status: PROVED.** This is a new explicit recurrence: order 7, integer polynomial coefficients of degree 63, valid for every n ≥ 0.
We also prove an explicit single-sum formula.
Minimal order is **not** claimed.
The proof was re-checked in a second, independent pass (own code from the definition, replay of the checkers, step-by-step reading); the minor exposition fixes from that pass are incorporated in the paper. It has not been refereed externally.

## Main theorems

Let a(n) be the number of arrangements of n copies each of 1,2,3,4 in which every prefix of length j has sum ≤ 5j/2.

1. **Single sum.** For n ≥ 1,
   a(n) = Σ_{l=0}^{n−1} 2^{2l+3} C(4n,l) (4n−3−3l)/(2n−1−l)² · C(2n−1−l, n−1−l)² · [C(2n+½, l+2) − C(2n, l+2)].
2. **Recurrence.** Σ_{j=0}^{7} r_j(n) a(n+j) = 0 for all n ≥ 0.
   - The r_j ∈ Z[n] have degree 63; they are listed in `certificates/order7_raw_operator.json`.
   - The leading coefficient r_7 has only positive coefficients, so the recurrence and a(0..6) = 1, 7, 403, 40350, 5223915, 783353872, 129141898872 determine the sequence.
   - For u_n = n!^4 a(n)/(4n)! the operator has degree 57 (`order7_operator.json`).

This answers the Kauers–Koutschan question (KK23, §4.3), which asked for a provable recurrence when not even a conjectural one was known.
The ansatz has 464 unknowns (512 in the raw normalisation), far more than the 134 known terms, which is why guessing failed.

## Proof outline (paper: `paper/main.pdf`, 10 pages)

1. Centre the letters: v ↦ 5 − 2v gives steps ±1, ±3. Give the four steps separate weights.
2. Kernel equation with three small roots, Vieta relations (3), elimination identity (4). This gives an algebraic equation in X = ac, Y = bd, H = a³d + bc³ with a unique branch.
3. A substitution, then multi-parameter Lagrange inversion, gives a positive triple sum.
4. Collapse to the single sum: residue evaluation; constant term of a logarithm; the discriminant factorisation; the generating function of Σ C(n,k)² v^k; Euler's transformation.
5. Gosper certificates for the two hypergeometric components give operators of order 3 (degree 14) and order 4 (degree 23), checked in Q(n,l). The boundaries are handled with a Γ-continuity argument.
6. An explicit Ore common left multiple A_*P = B_*Q = C·L, with C > 0; then the conversion to the raw operator.

## Prior art and attribution

- The question was raised by Kauers and Koutschan (arXiv:2303.02793).
- The sequence is due to A. P. Heinz; the b-file to Heinz and Kotesovec.
- Related methods: the kernel method of Banderier–Flajolet and of Banderier et al. for basketball walks (arXiv:1609.06473).
- No previous recurrence was found (searched November 2026 and again on 2026-12-01).
- The proof was generated with AI assistance (GPT-6-Pro) and independently checked with Claude.

## Reproduce

- **Paper:** run `pdflatex main.tex` twice in `paper/`.
- **Package checker:** `code/package/verify_proof.py`, about 5 s.
- **Independent scripts:** see `code/README.md`. They take about 2 min plus 8 min for the pointwise telescoping check.
- **Certificates:** in `certificates/`, with `SHA256SUMS`.
- **Lean:** from `solutions/`, run `lake build P09_A215562`, about 3 min.

## Lean status (statements + certificate layer)

Machine-checked by `native_decide` on a small verified polynomial library and transported to statements ∀ n l ∈ ℚ:
- the definition, with a(0..2) computed from it;
- all certificate identities after clearing denominators;
- the 16 Ore coefficient identities;
- the raw conversion;
- numerics: the single sum agrees with the whole b-file, and the recurrence holds on the b-file and on the single sum for n ≤ 200.

Proved in Lean (modulo those checks):
- the diagonal coefficient of the weighted walk kernel counts the original words at every length;
- both component recurrences and L u = 0 for every nonnegative index, by truncating on the actual support and summing a finite difference;
- the factorial algebra converting L to the raw recurrence.

The positive-sum bridge, reduction to the single sum and recurrence are proved for all stated indices. The single-sum theorem uses the standard Lean axioms. The recurrence also uses the finite certificate checks listed in the audit.

See [the Lean audit](lean/AUDIT.md).
