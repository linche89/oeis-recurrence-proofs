# A264947: the completed scalar recurrence construction

The primary result is an explicit scalar polynomial-coefficient recurrence
with shifts 0 through 416, valid for every integer `n>=1`. Its coefficients
are fixed finite expressions in the supplied integer component arrays.
The self-contained all-index proof is
`../root/squarefree_global_recurrence10.md`.

The complete machine-readable coefficient specification is
`recurrence_spec.json`. Form the integer matrices A,W and scalar B described
there, then put

\[
G=WW^{\mathsf T},\qquad
\chi(z,n)=\det(zI_{417}-G(n)),\qquad
q=\frac{\chi}{z\,\operatorname{gcd}_z(\chi,\partial_z\chi)},
\]

where the gcd is monic over `Q(n)`. The coefficient column is

\[
(P_0,\ldots,P_{416})^{\mathsf T}=B\,q(G)e_{416}.
\]

The proof establishes `P_j in Z[n]`, `P_416` nonzero, and
`sum_j P_j(n)*a(n+j)=0` for every `n>=1`, including any zero of a component
leading coefficient. A uniform coefficient-degree bound is 35,692,384.

## What has been evaluated

All four nonconstant spectral component certificates and their chosen
Mellin recurrences have exact integer or rational-function proofs. The
global primary coefficient formula has a complete algebraic proof and an
exact expansion implementation in `symbolic_coefficients.py`.

The full 416-state characteristic polynomial, its gcd, and the 417 expanded
scalar coefficient arrays have not been computed. The determinant/gcd
representation is the delivered coefficient representation. Its theorem
does not depend on a guessed rank or an uncomputed rank selection.

The additional cofactor construction in `proof.md` is an independently
valid alternate formula. Its exact rank bounds are 406 through 407, obtained
from a nonzero 406-by406 finite-field minor and nine exact independent
kernel columns. The numerical choice of its epsilon exponent is retained
as an auxiliary quantity; it is absent from the primary formula above.

`verification.json` records replayed input hashes, the exact rank witness,
the cleared-state identity, exact small examples of the primary expansion
algorithm, and five independent original-sequence diagnostics. Those last
checks use fixed epsilon cofactors. They diagnose normalization and shifts;
they are expressly separate from evaluating the primary q(G) coefficients.
The n=1 cofactor specialization is zero; n=2,7,31,100 give nonzero checks.

## Reproduction

From this directory:

```bash
python verify_global.py recurrence_spec.json \
  --terms ../combinatorics10/terms_mod_1000000007.txt \
  --output replay_verification.json
```

This takes about 20 seconds in the recorded environment and uses Python,
SymPy, and NumPy. To independently replay the integer common-factor
inclusions as well, add `--exact-kernel`; that additional check uses a C++17
compiler and GMP and takes several minutes. These inclusions were already
verified in the supplied exact reports.

The primary algebraic expansion algorithm can be inspected or exercised on
small exact examples with:

```bash
python symbolic_coefficients.py --self-check
```

An intentional full expansion is available through `--spec ... --output ...`.
Its possible large cost is why the compact determinant/gcd representation
is supplied. The package-level optional check registrations are in
`checks_extra.json`, and the byte-exact inventory is in `FORMAL_FILES.json`.
