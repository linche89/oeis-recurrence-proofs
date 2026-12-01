# Type-22 formal proof package

The preferred output is `orbit22_recurrence_order12.json`: a component
recurrence of order 12 and coefficient degree 54, valid for every `n>=1`.
Its forward leading coefficient is nonzero at every such integer. This
component joins the other four spectral types through the separate global
Mellin/trace and scalar-combination proofs.

## Minimal proof data

| File | Role |
|---|---|
| `proof22.md` | Derivation, exact full Jacobian, component proof, recurrence conversion |
| `connection22.json` | The two rational connection matrices and six exact primitives |
| `orbit22_operator.json` | Proved differential operator of order 6 and coefficient degree 64 |
| `orbit22_certificate.json` | 311 literal rational functions proving that base operator |
| `orbit22_small_54_12.json` | Proved Euler operator of order 54 and `t` degree 12 |
| `orbit22_small_54_12_multiplier.json` | Full integer Ore identity, including all 49 multipliers |
| `orbit22_recurrence_order12.json` | All 13 integer recurrence coefficients, in ascending powers of `n` |
| `optimized_verification22.json` | Exact leading-factor and shifted-positive-polynomial data |

The expanded multiplier file is approximately 54.7 MB. It is an actual
finite polynomial certificate, not a pointer to an unperformed computation.
A compressed archive is suitable for distributing it.

## Formal replay

From the project root:

```bash
python research/continuation_10_14/spectral22/verify_orbit22.py
python research/continuation_10_14/spectral22/verify_optimized22.py
```

The first checker reconstructs the intended spectral resultant, color
discriminant, and full Mellin Jacobian. It verifies all connection, amplitude,
Hermite, and final operator identities over exact rational-function fields.
The current formal-input replay passed in 51.809 seconds.

The second checker uses the stored multiplier polynomials directly. It
independently checks the base operator's integer falling-factorial conversion,
then evaluates the whole Ore identity by Horner steps with exact integer
polynomials. It performs no polynomial division, CRT, or interpolation.
It also checks all 13 Mellin coefficients and the strict positivity proving
forward nonsingularity. The current replay passed in 97.538 seconds.

Both checkers read formal filenames only; no `*_candidate.json`, modular jet,
or reconstruction output is required.

| File | Replay role |
|---|---|
| `verify_orbit22.py` | Read-only base proof checker |
| `verify_optimized22.py` | Frozen-multiplier and recurrence checker |
| `formal_replay22.log` | Base check transcript |
| `optimized_replay22.log` | Optimized check transcript |
| `optimized_replay22.json` | Exact replay report and source hashes |
| `verification22.json` | Original base check report |
| `integer_poly_fast.py` | Optional exact multiplication wrapper; ordinary arithmetic fallback |
| `integer_poly_fast.cpp` | Portable source for the optional GMP accelerator |

To build the optional accelerator, from this directory run:

```bash
g++ -O3 -std=c++17 -shared -fPIC integer_poly_fast.cpp -lgmpxx -lgmp -o libinteger_poly_fast.so
```

The proof uses only exact integer/rational arithmetic. The shared library
changes computation time, not the identities or accepted result. It is not
necessary to include a platform-specific binary in the package.

`prove_small_operator_pseudodiv.py` is an optional reconstruction of the
integer multipliers from the two formal operators. It also reads only
formal filenames. The main replay checker above is stronger for auditing
frozen artifacts because it checks the stored multipliers without deriving
replacement values.

## Excluded discovery data

The jet engine, finite-field searches, Chinese-remainder lifting scripts,
candidate files, unoptimized order-60 recurrence, and their temporary
outputs are unnecessary for replaying the preferred result. They may remain
in the research workspace, but are not dependencies of this package.

`formal_manifest.json` records SHA-256 hashes and sizes for all listed
proof/checker/report files. This package establishes the type-22 component;
the statement about the original whole sequence depends on the separate
five-component assembly.
