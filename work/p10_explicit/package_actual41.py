"""Build a standalone ZIP to replay the short A264947 certificate."""
from hashlib import sha256
from pathlib import Path
from tempfile import NamedTemporaryFile
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parents[2]
WORK = Path("work/p10_explicit")
PROBLEM = Path("solutions/P10_A264947")
CERT = PROBLEM / "certificates"
CODE = PROBLEM / "code/independent"
TARGET = ROOT / PROBLEM / "A264947-order41-certificate.zip"
SOURCES = [
    *(CERT / f for f in ("actual41_primitive.json.gz", "independent_a264947_n1_80_exact.txt",
                         "oeis_b264947.txt")),
    *(CERT / "actual41_short" / (f+".json.gz") for f in
      ("compact31_primitive", "compact211_primitive", "compact_pair28_primitive", "residual_pair_K20")),
    *(CERT / "research/continuation_10_14" / f for f in
      ("global10/recurrence_spec.json", "global10/common_211_31_order4.json",
       "spectral31/orbit31_operator.json", "spectral31/orbit31_recurrence_order253.json",
       "combinatorics10/orbit211_operator.json", "combinatorics10/orbit211_recurrence_order145.json",
       "combinatorics10/common_22_211_order4.json")),
    *(CODE / (f+".py") for f in
      ("desingularize_period", "generate_actual_terms", "probe_period_gcrd", "verify_actual41", "verify_component_values",
       "verify_euler_candidate", "verify_fifth_prolongation", "verify_restricted_period_kernel")),
    *(WORK / (f+".py") for f in
      ("check_actual_right_factor", "double", "period41_image", "probe_period_residual", "ratrec",
       "verify661_local", "verify_actual41_exact_prefix", "verify_actual41_initial_state",
       "verify_actual41_tradeoff", "verify_actual_pair", "verify_adjacent", "verify_compact_generator",
       "verify_residual22")),
]

README = """# A264947 order-41 recurrence and certificate

Extract the ZIP, open a terminal in the directory containing this README, and run

```sh
python -m pip install numpy python-flint
python solutions/P10_A264947/code/independent/verify_actual41.py --short
```

The certificate uses local files. It was tested with Python 3.13.5, NumPy 2.3.3
and python-flint 0.9.0. SHA256SUMS lists the digest of every payload file.

## The recurrence

In `solutions/P10_A264947/certificates/actual41_primitive.json.gz` the entry
`coefficients[j][k]` is a signed hexadecimal string. With `c = int(entry,16)`,
put `p_j(n) = sum_k c[j,k] * n**k`. Then

```
sum_{j=0}^{41} p_j(n) a(n+j) = 0     (n >= 1).
```

The table has degree 844, content one and 35,486 nonzero integer entries.
Its largest absolute entry has 5,101 bits. The leading coefficient has no
nonnegative integer root. The certification also checks n=0 with a(0)=1.
For forward evaluation the first 41 positive-index counts suffice.

## Why the replay proves the identity

The mathematical inputs are the established decomposition of A264947 into
five spectral components (types 4, 31, 22, 211 and 1111), their certified
recurrences and the counting values through a(52). Those values are taken
from the supplied exact count table and compared with the supplied OEIS table.
The component equations and the two Euler differential operators used by
the replay are included in `certificates/research/continuation_10_14` under
the solution directory. As in the spectral decomposition theorem, the
closed-torus Mellin integral gives the actual periods; its integration-by-parts
identities also apply after the indicated Euler prolongations. The original
shift equations have invertible state transitions at every integer n >= 4,
which transports polynomial identities for their solution modules to this ray.

The four auxiliary tables are in `certificates/actual41_short`. Their
orders and coefficient degrees are

| Table | Order | Degree |
|---|---:|---:|
| compact31_primitive (G31) | 20 | 249 |
| compact211_primitive (G211) | 20 | 146 |
| compact_pair28_primitive (Lambda) | 28 | 285 |
| residual_pair_K20 (K) | 20 | 162 |

The program checks exact Ore right divisions over Q(n), with shift S acting
by S f(n) = f(n+1) S. The first Euler prolongation for type 31 and the first
and fifth prolongations for type 211 reduce the original state dimensions
253 and 145 to at most 20. Regular modular rank witnesses supply the upper
bounds. Exact right divisions by G31 and G211 attain them, identifying the
greatest common right divisors that kill the two actual components.

P41 kills the types 4, 31 and 1111 individually. Lambda annihilates the sum
of types 22 and 211. Both Lambda and P41 are right multiples of K.
The verifier checks the leading coefficients of Lambda and K on n >= 4.
In the 28-dimensional Lambda state at n=4 the first eight P41 residuals form
an observation matrix whose first eight columns have determinant 247991842
modulo 998244353. Its kernel therefore has dimension 20 over Q. This kernel
is exactly the space of solutions of K, because K has order 20 and divides
both operators. Thus eight integer zero residuals suffice to place the actual
pair in the K solution space and prove every subsequent residual vanishes.
The direct checks at n=0 through 11 use counts only through a(52).

The order-41 identity supplies an upper bound on the minimal order for this
particular counting sequence. Its exact minimal order remains open.
"""


def create():
    payload = {path.as_posix():(ROOT / path).read_bytes() for path in SOURCES}
    payload["README.md"] = README.encode("utf-8")
    payload["SHA256SUMS"] = "".join(f"{sha256(data).hexdigest()}  {name}\n"
                                    for name,data in sorted(payload.items())).encode("ascii")
    with NamedTemporaryFile(dir=TARGET.parent, suffix=".zip.tmp", delete=False) as stream:
        temp = Path(stream.name)
    try:
        with ZipFile(temp, "w") as archive:
            for name, data in sorted(payload.items()):
                entry = ZipInfo(name)
                entry.create_system = 3
                entry.external_attr = 0o100644 << 16
                method = ZIP_STORED if name.endswith(".gz") else ZIP_DEFLATED
                archive.writestr(entry, data, compress_type=method, compresslevel=6)
        temp.replace(TARGET)
    finally:
        temp.unlink(missing_ok=True)
    print(f"{TARGET} ({TARGET.stat().st_size:,} bytes, {len(payload)} entries)")


if __name__ == "__main__":
    create()
