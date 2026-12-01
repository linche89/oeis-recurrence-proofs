# Code for P10 (A264947)

Run every command from the folder `P10_A264947`. The scripts need Python 3.12+ with sympy and numpy, plus g++ (C++17) with OpenMP and the GMP C library (`libgmp`).

## (a) The package's own checkers: `code/package/` + `certificates/`

`code/package/` holds the scripts (`.py`, `.cpp`, `.md`, logs) from the proof package
(`oeis_10_14_continuation_2026-11-28`). They are kept in their original layout `research/continuation_10_14/<module>/`. The data files (`.json`, `.txt`) are in `certificates/` with the same layout.

`code/replay_package.py` merges the two trees into a temporary directory, so every file stays byte-identical and the package's SHA-256 manifests still apply. It then runs the package's `run_checks.py` there. The only change to `run_checks.py` is that the three #14 checks were removed.

```
python code/replay_package.py --check-files                                       # manifests and hashes
python code/replay_package.py --proofs --lower-bounds --diagnostics --output code/runs/full_replay
python code/replay_package.py --check type4_base                                   # one check
python code/replay_package.py --regenerate-terms                                   # optional, about 10 min: recount a(n) mod p, n <= 1000 / 1480
```

Expected result of the second command: all 18 checks PASS (`code/runs/full_replay/report.json`).

| check | seconds (32 cores) |
|---|---|
| type4_base | 27 |
| type4_optimized | 1.4 |
| type22_base | 35 |
| type22_optimized | 68 |
| type31_base | 84 |
| type31_mellin | 0.5 |
| type211_base | 67 |
| type211_mellin | 4.3 |
| shared_22_211 | 5.8 |
| minor_numpy | 2.7 |
| minor_numpy_36_37 | 8.8 |
| minor_numpy_37_36 | 8.2 |
| minor_cpp | 2.5 |
| counting_prefix | 1.2 |
| global_scalar_structure | 5.3 |
| shared_211_31 | 167 |
| global_cofactor_diagnostics | 17 |
| global_symbolic_small_examples | 0.5 |

Total: about 10 minutes.

**Environment fixes** (made in the launcher; no package file is changed):

1. **Missing `gmpxx.h`.** `code/compat/gmpxx.h` is a minimal `mpz_class` built on the C library `libgmp`. `code/compat/libgmpxx.a` is an empty archive that satisfies `-lgmpxx`. The launcher exports both through `CPLUS_INCLUDE_PATH` and `LIBRARY_PATH`. This affects `shared_22_211` and `shared_211_31`, which are exact remainder checks with GMP integers. It also affects the optional accelerator for `type22_optimized`; that check is exact either way, and the fallback pure-Python multiplication gave the same PASS in the reviewer's first replay.
2. **Windows DLL clash.** A foreign `libstdc++-6.dll` found earlier on `PATH` made the compiled `rank_minor` segfault (`minor_cpp` FAIL). The launcher puts the directory of `g++` first on `PATH`. Builds with `-shared` (the ctypes accelerator) are linked with `-static` through a generated `g++.bat` wrapper.

## (b) Independent reviewer code: `code/independent/`

This code was written independently of the package.

| script | what it does | runtime |
|---|---|---|
| `run_count.py [NMAX]` (uses `count.cpp`) | exact A264947(1..NMAX) by per-row content DP plus two-row convolution, mod 13 primes and CRT; compares with the OEIS b-file and with both package tables | 80: about 5 min; 30: 3 s |
| `spantest.py <p> <N> [k]` | checks that a(1..N) mod p lies in the span of the solution spaces of the five component recurrences; `k` adds 1 to a(k) as a negative control | 1000000007 1000: 20 s |
| `lb.py` | independent full-rank check of the two 1406×1406 exclusion matrices mod 65521 | 35 s |
| `jac.py` | numerical check of the partial-fraction formula; symbolic check of the type-4 and type-31 Jacobians | 10 s |
| `prodb.py` | numerical check of prod b_i = −V(w)²/(3 disc p) | 1 s |

Expected output:
- `run_count.py 80`: "OEIS b-file agreement: 80 of 80", and both tables PASS.
- `spantest.py 1000000007 1000`: rank 405, 0 inconsistent rows. With `950` as the third argument: 1 inconsistent row.
- `spantest.py 65521 1480`: rank 405, 0 inconsistent rows.
- `lb.py`: `(1406, 1406)` twice.

### Compact Euler operators for periods 211 and 31

With `python-flint` installed, these commands check the two order-20 recurrences directly against the original Hermite differential operators.

```sh
python code/independent/compact_euler_remainders.py 211
python code/independent/compact_euler_remainders.py 31
```

The checker applies inverse Mellin to the archived compact recurrence and reduces each Euler derivative over the integer polynomial ring. Writing the original leading polynomial as `G*S` keeps the common denominator of jet number `n` at `G*S^n`. Each division by `G` is checked with its exact remainder. For type 211 all nine final remainder polynomials vanish after 137 transitions, and for type 31 all sixteen vanish after 233. The complete runs took about two minutes and 23 minutes on a single core.

The corresponding Lean checks are `P10_A264947.CompactEulerVerified211` and `P10_A264947.CompactEulerVerified31`. Their full single-core runs took about eight minutes and 51 minutes, respectively, and produced the public witnesses in `CompactEulerData211` and `CompactEulerData31`.

## (c) Lean data generator

`python code/lean_gen/gen_data.py` regenerates `lean/P10_A264947/Data.lean` from `certificates/`.

The following command regenerates the primitive Euler rows and leading factors used by the Lean checker.

```sh
python code/lean_gen/compact_euler_input.py 211 31
```
