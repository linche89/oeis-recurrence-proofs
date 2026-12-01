# #8: OEIS A215570, the Kauers–Koutschan order-3 recurrence

**Status: PROVED.** The conjectured order-3, degree-15 recurrence (KK23, Conjecture 15) holds for every n ≥ 0.
The proof was re-checked in a second, independent pass (own code from the definition, replay of the checkers, step-by-step reading); the minor exposition fixes from that pass are incorporated in the paper. It has not been refereed externally.

## Main theorem

Let a(n) be the number of arrangements of n copies each of 1,2,3,4,5 in which every prefix of length j has sum ≤ 3j.
Then, for all n ≥ 0,

```
3(n+1)(n+2)^3(n+3)^4(n+4)^2(3n+8)(3n+10)(65n^3+398n^2+781n+496) a(n+3)
 - 20(n+1)(n+2)^3(n+3)^2(5n+11)(5n+12)(5n+13)(5n+14)(910n^5+11032n^4+52047n^3+119686n^2+134365n+58980) a(n+2)
 + 25(n+1)(n+2)(5n+6)...(5n+9)(5n+11)...(5n+14)(2015n^5+24428n^4+114387n^3+258294n^2+281088n+118368) a(n+1)
 - 250(5n+1)...(5n+4)(5n+6)...(5n+9)(5n+11)...(5n+14)(65n^3+593n^2+1772n+1740) a(n) = 0.
```

The proof also gives two closed forms:
- **Positive formula.** a(n) = C(5n,n) · (4n)!/(n!(3n+1)!) · [x^n] (1+x)^{3n+1}(1−x)^{−2n} Σ_j C(n,j)^2 x^j.
- **Two-sum formula.** n!^3(n+1)!^2/(5n)! · a(n) = Σ_j (T_{1/2}(n,j) − T_0(n,j)), a difference of two terminating hypergeometric sums with half-integral binomials.

## Proof outline (paper: `paper/main.pdf`, 10 pages)

1. Centre the letters (v ↦ 3 − v) and delete the zero steps. This turns the count into nonnegative excursions with each of the steps +2, +1, −1, −2 used exactly n times.
2. Give the four step types separate weights, so that b(n) = [a^n b^n c^n d^n] E.
3. Kernel equation and the two small roots. Vieta's relations then give an algebraic equation for E in X = ad, Y = bc, H = ac² + db². The root with constant term 1 is unique.
4. Lagrange inversion gives the positive formula. A Legendre-polynomial residue computation turns it into the two-sum formula.
5. Two Zeilberger/Gosper certificates prove the recurrence. They are identities in Q(n,j).
6. The boundary terms are handled with pole-free Γ-forms and a continuity argument. The cases n ≤ 3 are checked directly.

## Computer-assisted parts

- The elimination identity, checked in SymPy.
- The two certificate identities in Q(n,j), checked three times: by the package checker, by an independent SymPy check, and by Lean `ring`.
- The normalisation polynomial identities, checked by the package checker and by Lean.
- The initial cases n ≤ 3.

None of these is a sampled or modular check.

## Prior art and attribution

- The recurrence was conjectured by Kauers and Koutschan (arXiv:2303.02793).
- The sequence was contributed by A. P. Heinz; the b-file is due to Kotesovec, Kauers and Koutschan.
- Related work: the basketball-walk kernel method (Banderier et al., arXiv:1609.06473) and Banderier–Flajolet (2002).
- No earlier published proof was found (searched 2026-12-01). On that date the problem was listed as open on lefttosolve.com, with one submitted proof awaiting a verdict.
- The proof was generated with AI assistance (GPT-6-Pro) and independently checked with Claude.

## Reproduce

- Paper: `cd paper && pdflatex main.tex && pdflatex main.tex`.
- Scripts: see `code/README.md`. The package checker `code/package/prove_a215570.py` takes about 10 s; the independent DP and the checks take a few minutes in total.
- Certificates: `certificates/` (with `SHA256SUMS`).
- Lean: from `solutions/`, run `lake build P08_A215570`.

## Lean status

Machine-checked:
- the definition of a(n) from the OEIS text, with a(0) and a(1) computed from it;
- the equality of that count and the positive finite sum for every n, by removing flat steps, solving the height recurrence, univariate Lagrange inversion and extracting the four marked step counts;
- the equality of the positive sum and the two-sum formula for all n by a coefficient transformation and the Legendre expansions;
- both certificate identities, the support and endpoint calculations, and the recurrence for the explicit two-sum formula for every n;
- the normalised-to-raw conversion, including the factorial algebra;
- numerics: the closed form equals the b-file for n ≤ 50, and the recurrence holds on the closed form for n ≤ 60.

The final theorem `P08.main` proves the order-three recurrence directly for the original ballot count at every n ≥ 0. Its dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The paper records the earlier certificate-layer formalization. The current axiom audit is in `lean/AUDIT.md`. From `solutions/`, run `lake build P08_A215570` and `lake env lean P08_A215570/lean/PrintAxioms.lean`.
