# Proofs for four OEIS sequences, checked in Lean

Che Lin, December 2026

This repository contains proofs of recurrences and congruences for four sequences in the OEIS. Each main statement is proved in Lean 4 from a literal definition of the counted objects. Each has a paper, exact certificates and scripts that replay them.

| Sequence | Result | Lean statements | Folder |
|---|---|---|---|
| [A264947](https://oeis.org/A264947) | An explicit recurrence of order 41 with polynomial coefficients of degree 844, valid for every n ≥ 0. Kauers and Koutschan proved that the sequence is D-finite and left a provably correct recurrence open. | `P10_A264947.Actual41.actual_count_recurrence_all` | [`solutions/P10_A264947`](solutions/P10_A264947) |
| [A215562](https://oeis.org/A215562) | A recurrence of order 7 and degree 63, valid for every n ≥ 0, and a single-sum formula for n ≥ 1. No recurrence had been conjectured. | `P09.main`, `P09.single_sum` | [`solutions/P09_A215562`](solutions/P09_A215562) |
| [A215570](https://oeis.org/A215570) | The order-3 recurrence conjectured by Kauers and Koutschan (Conjecture 15), for every n ≥ 0. | `P08.main` | [`solutions/P08_A215570`](solutions/P08_A215570) |
| [A172572](https://oeis.org/A172572) | Koutschan's conjectured order-3 recurrence, and Bala's two conjectured supercongruences for every prime p and all n, r ≥ 1. | `P04_A172572.main_recurrence`, `P04_A172572.bala_one`, `P04_A172572.bala_two` | [`solutions/P04_A172572`](solutions/P04_A172572) |

The questions and conjectures are from M. Kauers and C. Koutschan, *Some D-finite and some possibly D-finite sequences in the OEIS*, J. Integer Sequences 26 (2023), [arXiv:2303.02793](https://arxiv.org/abs/2303.02793), and from the OEIS entries.

## Status

- **Checked in Lean.** All statements in the table compile with Lean 4 and Mathlib v4.33.0, and none depends on `sorryAx`. The sequence definitions are in `solutions/<folder>/lean/<folder>/Defs.lean`.
- **Axioms.** The A172572 and A215570 theorems and the A215562 single-sum formula use only `propext`, `Classical.choice` and `Quot.sound`. The A215562 recurrence and the A264947 theorems also use `native_decide` for finite certificate computations. `native_decide` trusts the Lean compiler in addition to the kernel.
- **Not refereed.** No external referee has reviewed these proofs. Lean checks the formal statements; whether each formal definition matches the OEIS definition is for the reader to judge.
- **AI assistance.** The proofs, certificates and Lean code were produced with AI assistance (GPT-6-Pro and Claude) and re-checked in a separate pass.

## Earlier work

Searched on 2026-12-01. The search is not exhaustive; please open an issue if you know of earlier work.

- **A264947, A215562.** No earlier recurrence was found.
- **A215570.** No earlier published proof was found. On 2026-12-01 the problem was listed as open on [Left to Solve](https://lefttosolve.com/p/oeis-a215570), with one submitted proof awaiting a verdict.
- **A172572.** A proof of the recurrence was posted earlier in [TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina) (commits dated 2026-10-29 to 2026-11-04). No priority is claimed for the recurrence. For the two supercongruences no earlier proof was found.

## Check the Lean proofs

Install [elan](https://github.com/leanprover/elan). Then, from `solutions/`:

```text
lake exe cache get
lake build
lake env lean audit.lean
```

`audit.lean` prints the axioms behind each main statement. The A264947 library is the slow part: its largest certificate takes about 50 minutes on one core.

Each problem folder has its own `README.md` with the theorem statements, a proof outline and the commands for the Python checkers, and a `lean/AUDIT.md` that lists what Lean proves and which finite computations it runs.

## Layout

```text
solutions/
  P04_A172572/  P08_A215570/  P09_A215562/  P10_A264947/
      README.md      statements, proof outline, how to reproduce
      paper/         LaTeX source and PDF
      lean/          Lean library and AUDIT.md
      certificates/  exact certificates, with SHA256SUMS
      code/          checkers and independent scripts
  shared/  SixColumns/      Lean modules used by more than one problem
  lakefile.toml  lake-manifest.json  lean-toolchain  audit.lean
work/p10_explicit/          scripts and small data cited by the A264947 paper
```

`work/p10_explicit` holds the scripts and small result files that the A264947 paper and verifier refer to. The large intermediate data of that computation (about 4.8 GB of modular images) are not included, so the scripts that read `.npz` files cannot be rerun from this repository alone. The order-41 recurrence does not depend on them: it is covered by the Lean proof and by the self-contained verifier in `solutions/P10_A264947/A264947-order41-certificate.zip`.

## License

- Code (Lean, Python, C++, shell): Apache License 2.0, see [`LICENSE`](LICENSE).
- Papers, documentation and certificate data: Creative Commons Attribution 4.0, see [`LICENSE-CC-BY-4.0.md`](LICENSE-CC-BY-4.0.md).
- Files copied from the OEIS (b-files and entry texts under `certificates/`) remain under the [OEIS license](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement).
