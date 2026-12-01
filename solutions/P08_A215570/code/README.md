# Reproducibility scripts for A215570 (#8)

Requirements: Python 3.13 with SymPy 1.14 (mpmath is included with SymPy), and g++ with OpenMP for the dynamic program.
Run every command from the folder it is listed under. Timings were measured on a 32-core Windows machine.

## `package/`: the proof package's own checker

| Command | Expected output | Time |
|---|---|---|
| `python prove_a215570.py` | five `PASS:` lines, then `The conjectured order-three recurrence is proved for every n>=0.` | ~10 s |

The checker is self-contained: the certificate polynomials are embedded in it. It verifies:
- the normalised operator against the original degree-15 operator;
- both Gosper identities (8), exactly in Q(n,j);
- the cases n = 0..3;
- the pole-free endpoint formulas and the finite-support telescoping;
- a small DP for n ≤ 6.

## `independent/`: the reviewer's scripts (written independently of the package)

| Command | What it checks | Time |
|---|---|---|
| `g++ -O2 -fopenmp -o dp.exe dp.cpp` then `python run_dp.py 5 80 960` | Exact count-vector DP from the definition for n ≤ 80 (CRT over 17 primes). Writes `dp_k5_N80.json` (a copy is included). | ~110 s |
| `python check_terms.py dp_k5_N80.json` | The OEIS recurrence for n = 0..77; formulas (5) and (7) of the paper for n ≤ 80. | ~5 s |
| `python kernel_elimination8.py` | Exact SymPy check that the Vieta system gives equation (1) times `-1/(aE(1-adE^2)^2)`. | ~1 s |
| `python kernel_series.py` | Enumerates weighted excursions to length 22 and checks equation (1). It also checks the A215562 analogue, eq. (5) of that paper. | ~1 s |
| `python sym8b.py` | Re-derives the shift ratios from the Γ-form and checks identity (8) for α = 0 and α = 1/2 in Q(n,j). | ~10 s |
| `python sym8.py` | Checks the telescoping (9) at every integer point 4 ≤ n ≤ 60, 0 ≤ j ≤ M, using the pole-free forms (10)–(11), with zero boundary terms. Also checks `G/(R·T) = 1` at non-integral n. Its first symbolic block reports `False` for α = 1/2 only because `combsimp` does not simplify half-integer Γ quotients; `sym8b.py` is the correct symbolic check. | ~30 s |
| `python gen_lean_cert8.py` | Regenerates `lean/P08_A215570/Certificate.lean` from the JSON. | ~5 s |
| `python gen_appendix_W.py` (run from the problem folder) | Regenerates `paper/appendix_W.tex`. | ~1 s |

Expected key output: `#8 recurrence checked n=0.. 77 failures []`, `formula (5) all n: True  formula (7): True`, `PASS: e2 = (explicit factor) * equation (1)`, `identity (8) zero: True` (twice), and `pointwise telescoping (9) ... True`.
