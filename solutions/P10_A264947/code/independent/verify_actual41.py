"""Replay the all-index certificate for the published recurrence of A264947.

    python solutions/P10_A264947/code/independent/verify_actual41.py
    python solutions/P10_A264947/code/independent/verify_actual41.py --short
    python solutions/P10_A264947/code/independent/verify_actual41.py --regenerate --workers 4

Dependencies are Python, NumPy, python-flint, the solution's certificates
and proof scripts, and work/p10_explicit in the repository. The five
published component-recurrence theorems and counting formula are inputs.
Missing modular traces are generated from the independent exact 80-term
prefix. Use --regenerate to recompute even the cached traces. The manifest
authenticates just the requested residue prefixes in a fixed binary format;
longer caches need not have the same NumPy file headers or trailing terms.
The independent --short proof uses the four supplied integer operators and
the first 53 counting values. It requires no trace manifest or CRT data.
"""

import argparse
import hashlib
import json
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from tempfile import NamedTemporaryFile, TemporaryDirectory

import numpy as np

from generate_actual_terms import generate


HERE = Path(__file__).resolve().parent
CERT = HERE.parents[1] / "certificates"
WORK = HERE.parents[3] / "work" / "p10_explicit"
LAST_REQUIRED = 5148  # direct adjacent-factor certificate at (r,d,Q)=(41,844,52)
CANDIDATE_SHA256 = "bc62af807ddb6b09e9b67d8d04f99116054e8730afbde09c01cde7a5fc5a7cd4"


def replay(script, *args):
    print(f"== {script.name} " + " ".join(map(str,args)), flush=True)
    subprocess.run([sys.executable, "-u", str(script), *map(str,args)], check=True)


def generate_trace(job):
    prime, last, cached, cache_dir = job
    values = generate(prime, last)
    if cached is not None:
        previous = np.load(cached, mmap_mode="r", allow_pickle=False)
        if not np.array_equal(previous[:last+1], values):
            raise ArithmeticError(f"independent regeneration disagrees modulo {prime}: {cached}")
        return prime, cached
    path = cache_dir / f"a_p{prime}.npy"
    with NamedTemporaryFile(dir=cache_dir, suffix=".npy", delete=False) as temp:
        tmp = Path(temp.name)
        try:
            np.save(temp, values, allow_pickle=False)
        except BaseException:
            temp.close()
            tmp.unlink(missing_ok=True)
            raise
    try:
        tmp.replace(path)
    finally:
        tmp.unlink(missing_ok=True)
    return prime, path


def trace_paths(primes, last, dirs, cache, regenerate, workers):
    paths = {}
    tasks = []
    for prime in primes:
        for folder in dirs:
            path = folder / f"a_p{prime}.npy"
            if path.is_file():
                values = np.load(path, mmap_mode="r", allow_pickle=False)
                if values.ndim == 1 and len(values) > last:
                    paths[prime] = path.resolve()
                    break
        if regenerate or prime not in paths:
            tasks.append((prime,last,paths.get(prime),cache))
    print(f"Manifest traces {len(primes)}, cached prefixes {len(paths)}, "
          f"independent generations {len(tasks)}", flush=True)
    if tasks:
        if any(cached is None for _,_,cached,_ in tasks):
            cache.mkdir(parents=True, exist_ok=True)
        if workers == 1:
            paths.update(map(generate_trace,tasks))
        else:
            with ProcessPoolExecutor(max_workers=workers) as pool:
                paths.update(pool.map(generate_trace,tasks,chunksize=1))
    return [paths[p] for p in primes]


def short_proof(candidate, cert_dir):
    # Eventual annihilations carry back to n=4 because all five original
    # state transitions are regular and invertible there.
    replay(HERE/"verify_component_values.py")
    # Confirm that the original Euler rows used in the modular rank witness
    # reproduce the supplied component recurrences under Mellin conversion.
    replay(HERE/"desingularize_period.py")
    # At one regular specialization the constraints leave at most twenty
    # original coordinates for each type. The exact right-factor divisions
    # then exhibit a full space of that dimension in characteristic zero.
    from probe_period_gcrd import compact_window, euler_pair, integer_prolongation
    from verify_fifth_prolongation import fifth_euler_rows, mellin
    prime=998244353
    for label in ("31","211"):
        old,_=euler_pair(label,prime)
        first,_=integer_prolongation(label)
        rules=[first]
        if label=="211":
            rules.append(mellin(fifth_euler_rows()))
        mod_rules=[[[int(c) for c in poly] for poly in row] for row in rules]
        cut=compact_window(old,mod_rules,4,20,prime,20)
        if cut.shape!=(20,20):
            raise ArithmeticError(f"incorrect compact determination for type {label}")
        print(f"type {label}: compact dimension at most 20 by modular constraint rank",flush=True)
    sys.path.insert(0,str(WORK))
    from verify_actual41_exact_prefix import check_integer_roots
    from verify_actual41_tradeoff import load_input
    rows=load_input(candidate)
    if max(abs(int(c)).bit_length() for poly in rows for c in poly)!=5101:
        raise ArithmeticError("unexpected integer coefficient height")
    check_integer_roots(candidate)
    replay(WORK/"verify_residual22.py",candidate)
    for source in ("old","first","candidate"):
        options=["--candidate",candidate] if source=="candidate" else []
        replay(WORK/"verify_compact_generator.py","31",source,"--factor",
               cert_dir/"compact31_primitive.json.gz",*options)
    replay(WORK/"verify_actual_pair.py","--cert-dir",cert_dir,"--candidate",candidate)
    replay(WORK/"verify_actual41_initial_state.py","--cert-dir",cert_dir,"--candidate",candidate)
    print("Verified the integer factor identities, the eight independent pair observations, "
          "and the exact initial residuals. The recurrence holds for all n >= 0.",flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--candidate",type=Path,default=CERT/"actual41_primitive.json.gz")
    ap.add_argument("--manifest",type=Path,default=CERT/"actual41_exact_prefix_5650.json")
    ap.add_argument("--trace-dir",type=Path,action="append",
                    help="trace source; repeat to use multiple directories")
    ap.add_argument("--cache",type=Path,default=WORK/"actual41_replay_cache",
                    help="read existing traces and save newly generated ones here")
    ap.add_argument("--regenerate",action="store_true",help="independently regenerate every listed trace")
    ap.add_argument("--workers",type=int,default=4)
    ap.add_argument("--short",action="store_true",
                    help="independent order-28 pair / order-20 kernel proof, using terms only through a(52)")
    ap.add_argument("--cert-dir",type=Path,default=CERT/"actual41_short",
                    help="factor certificates for the short proof")
    args = ap.parse_args()
    if hashlib.sha256(args.candidate.read_bytes()).hexdigest()!=CANDIDATE_SHA256:
        raise ValueError("the operator differs from the published signed-hex certificate")
    if args.short:
        if args.regenerate:
            ap.error("--regenerate applies to the window proof")
        short_proof(args.candidate,args.cert_dir)
        return
    manifest = json.loads(args.manifest.read_text(encoding="utf-8"))
    primes = manifest["primes"]
    last = manifest["last_term"]
    if (args.workers < 1 or manifest["format"] != "A264947-exact-prefix-v2"
            or manifest["prime_count"] != len(set(primes)) or len(primes) != len(set(primes))
            or last < LAST_REQUIRED or manifest["last_residual"] != last-41
            or hashlib.sha256(args.candidate.read_bytes()).hexdigest() != manifest["candidate_sha256"]):
        raise ValueError("invalid certificate inputs, candidate digest, or insufficient exact prefix")

    replay(WORK/"verify406_char0.py")
    replay(HERE/"verify_component_values.py")
    for label in ("31","211"):
        replay(HERE/"expand_period_recurrence.py","--type",label,"--verify",
               CERT/f"type{label}_balanced_mellin.json.gz")
    replay(HERE/"desingularize_period.py")
    replay(HERE/"verify_restricted_period_kernel.py")
    replay(HERE/"verify_fifth_prolongation.py")
    replay(WORK/"verify_actual41_tradeoff.py","--input",args.candidate)
    replay(WORK/"verify_residual22.py",args.candidate)
    # Certify the type-22 row-degree budget 6w-24 used in the window bound.
    from verify_compact_prefix_windows import adjacent_divisor
    from flint import fmpz_poly
    record = json.loads((CERT/"research/continuation_10_14/global10/recurrence_spec.json").read_text())
    type22 = next(r["coefficients"] for r in record["components"] if r["label"] == "22")
    if adjacent_divisor([fmpz_poly(list(map(int,b))) for b in type22]).degree() != 48:
        raise ArithmeticError("unexpected type-22 adjacent divisor")
    replay(HERE/"verify_compact_prefix_windows.py","--order",41,"--degree",844,"--rank-bound",52,
           "--right-factor",args.candidate,"--adjacent-factor")

    cache = args.cache.resolve()
    dirs = [cache, *(args.trace_dir if args.trace_dir is not None else
                     (WORK/"terms52", WORK/"actual41_extra_terms"))]
    paths = trace_paths(primes,last,dirs,cache,args.regenerate,args.workers)
    with TemporaryDirectory(prefix="a264947-proof-") as tmp:
        trace_list = Path(tmp)/"traces.json"
        trace_list.write_text(json.dumps(list(map(str,paths))),encoding="utf-8")
        replay(WORK/"verify_actual41_exact_prefix.py",cache,args.candidate,"--last",last,
               "--trace-list",trace_list,"--replay",args.manifest,"--workers",args.workers)
    print(f"Verified integer residuals for n=0..{last-41} and finite-to-global "
          f"criterion requiring a({LAST_REQUIRED}). The recurrence holds for all n >= 0.",flush=True)


if __name__ == "__main__":
    main()
