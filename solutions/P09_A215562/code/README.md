# Reproducibility scripts for A215562 (#9)

Requirements: Python 3.13 and SymPy 1.14; g++ with OpenMP for the dynamic program; NumPy only for `single_sum.py` run as `__main__`.
Run each command from the folder it is listed under.

## `package/`: the proof package's checkers

The only change from the package is in `verify_proof.py`: the data directory now points to `../../certificates`.

| Command | Expected output | Time |
|---|---|---|
| `python verify_proof.py` | six `PASS` lines and `ALL EXACT CHECKS PASSED.` | ~5 s |
| `python positive_formula.py` | `PASS: positive finite formula versus original balanced prefix walks n=0..10.` | ~5 s |

`verify_proof.py` checks:
- the kernel elimination and the substitution (7);
- both Gosper certificates (20)–(22) in Q(n,l), plus the exceptional indices;
- the Ore common multiple A_*P = B_*Q = C·L;
- the raw operator;
- the dynamic program against the single sum for n ≤ 10.

`single_sum.py` provides functions imported by `verify_proof.py`. Its `__main__` block needs a file (`terms_mod_1000000007.txt`) that the package did not ship, so do not run it directly.

## `independent/`: the reviewer's scripts (written independently of the package)

| Command | What it checks | Time |
|---|---|---|
| `g++ -O2 -fopenmp -o dp.exe dp.cpp` then `python run_dp.py 4 250 2020` | Exact count-vector DP from the definition for n ≤ 250, using CRT over 34 primes. Writes `dp_k4_N250.json` (included). | ~2 min |
| `python check_terms.py dp_k4_N250.json` | The raw order-7 recurrence for n = 0..243, and the single sum (16) for n ≤ 250. | ~10 s |
| `python kernel_vieta9.py` | The Vieta relations (3) (Lemma 3.2 of the paper). | ~2 s |
| `python kernel_series.py` | Weighted excursions to length 22 satisfy eq. (5). The A215570 analogue is checked too. | ~1 s |
| `python collapse_checks9.py` | The CT-log factorisation, the discriminant (13), the log-derivative identity, and Euler's transformation and (15) for n ≤ 25. | ~20 s |
| `python mid9.py` | (10) for n ≤ 24; the positive triple sum (8) against the DP for n ≤ 30; (14) and (15) for n ≤ 19. | ~10 s |
| `python sym9.py` | The telescoping identity (23) for both components as an identity in Q(n,l). The shift ratios are re-derived from the Γ-form. | ~80 s |
| `python num9.py` | The component recurrences exactly for n ≤ 149, and pointwise telescoping including both endpoints for r+2 ≤ n ≤ 39. | ~8 min |
| `python ore9.py` | My own Ore multiplication: A_*·P = B_*·Q = C·L, with positivity and degrees. | ~3 s |
| `python ore9b.py` | Exact conversion between L and the raw operator (polynomial identity). | ~3 s |
| `python gen_lean_data.py` | Regenerates the data part of `lean/P09_A215562/Data.lean` (as `data9_body.lean`). | ~80 s |
