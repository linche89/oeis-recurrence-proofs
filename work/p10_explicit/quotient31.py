"""Recover a common multiple through its integer right quotient by component 31.

    python quotient31.py project V_p.npz Xedges_p.npz --max-order 661 --edges 8
    python quotient31.py project Y256_p.npz Xfull_p.npz
    python quotient31.py lift --pivot D --quotient-out X.json.gz Yint.npy Xfull1.npz Xfull2.npz
    python quotient31.py extract Yint.npy X.json.gz
    python quotient31.py certify X.json.gz Y.json.gz --compare-y Yint.npy
    python quotient31.py certify Xint.npy Yint.npy

Project accepts a canonical Y or the entire RREF R in canon.py's format.
The saved X array has axes (basis row, quotient shift, ascending n-power).
Lift uses complete single-row images obtained from canonical Y, with D equal
to the integer coefficient at Y's monic RREF pivot. Extract accepts the
primitive Y with positive leading coefficient in its highest shift.
The public X.json.gz contains signed hexadecimal integer strings in ascending
shift and power and a fingerprint of the packaged right factor. To replay,
certify multiplies X by L31 over Z[n][S] and checks the remaining four
components by exact polynomial identities. Optional .npy inputs with object
arrays are for trusted local data.
"""

import argparse
import gzip
import hashlib
import json
import math
import operator
from pathlib import Path

import numpy as np
from flint import fmpz_poly, nmod_poly

from verify661_local import EXPECTED, X as VARIABLE, integer_content, load_components, verify_component


def source_rows(archive, max_order):
    if "R" in archive:
        matrix = archive["R"]
        rank, width = matrix.shape
        powers = int(archive["D"]) + 1
        if width != int(archive["W"]) * powers:
            raise ValueError("RREF width mismatch")
        rows = matrix.reshape(rank, -1, powers)[:, ::-1, ::-1]
    else:
        rows = archive["Y"][None, :, :]
    if max_order is not None:
        if max_order < 0:
            raise ValueError("negative order cap")
        # RREF pivot order is descending in shift, so these rows span the cut.
        keep = ~rows[:, max_order + 1:, :].any(axis=(1, 2))
        rows = rows[keep, :max_order + 1, :]
    if not len(rows):
        raise ValueError("no source row within the order cap")
    return rows


def quotient_image(rows, component, prime, edges=None):
    s = len(component) - 1
    m = rows.shape[1] - 1 - s
    degree = rows.shape[2] - 1 - max(q.degree() for q in component)
    if m < 0 or degree < 0 or (edges is not None and edges <= 0):
        raise ValueError("invalid order, degree, or edge width")
    rank = len(rows)
    left_count = (m + 2) // 2
    width = m + 1 if edges is None else edges
    left = range(min(left_count, width))
    right = range(m, max(left_count - 1, m - width), -1)
    shifts = sorted([*left, *right])
    position = {j: i for i, j in enumerate(shifts)}
    result = np.zeros((rank, len(shifts), degree + 1), dtype=np.int64)
    source = [nmod_poly([int(c) % prime for c in q], prime) for q in component]
    translates = {j: nmod_poly([j, 1], prime) for j in shifts}
    for direction, steps in [(1, left), (-1, right)]:
        known = {}
        for j in steps:
            t = j if direction == 1 else j + s
            rhs = [nmod_poly(list(map(int, row[t])), prime) for row in rows]
            for i in range(j - direction, j - direction * (s + 1), -direction):
                if i not in known:
                    break
                factor = source[t - i](translates[i])
                for row_index, q in enumerate(known[i]):
                    rhs[row_index] -= q * factor
            diagonal = source[t - j](translates[j])
            if diagonal.is_zero():
                raise ValueError(f"component endpoint vanished modulo {prime}")
            quotients = []
            for row_index, dividend in enumerate(rhs):
                q, remainder = divmod(dividend, diagonal)
                if remainder or q.degree() > degree:
                    raise ValueError(f"non-polynomial or unexpected quotient at shift {j}")
                coeffs = [int(c) for c in q]
                result[row_index, position[j], :len(coeffs)] = coeffs
                quotients.append(q)
            known[j] = quotients
    return np.array(shifts, dtype=np.int64), result


def project(args, component):
    with np.load(args.input) as archive:
        p = int(archive["p"])
        rows = source_rows(archive, args.max_order)
        canonical = "Y" in archive and "R" not in archive
        shifts, values = quotient_image(rows, component, p, args.edges)
    np.savez_compressed(args.output, p=p, order=rows.shape[1]-1,
                        shifts=shifts, X=values, canonical=canonical)
    print(f"p={p}, {len(rows)} rows, {len(shifts)} quotient shifts")


def integer_rows(values):
    if values.ndim != 2 or not values.size:
        raise ValueError("expected a nonempty 2D integer array")
    rows = []
    for row in values:
        if any(isinstance(v, (bool, np.bool_)) for v in row):
            raise ValueError("boolean coefficient")
        rows.append(fmpz_poly([operator.index(v) for v in row]))
    while rows and not rows[-1]:
        rows.pop()
    if not rows:
        raise ValueError("zero operator")
    return rows


def rectangular(rows):
    width = 1 + max(pol.degree() for pol in rows)
    result = np.zeros((len(rows), width), dtype=object)
    for j, pol in enumerate(rows):
        result[j, :len(pol)] = list(map(int, pol))
    return result


def ore_product(rows, component):
    product = [fmpz_poly([]) for _ in range(len(rows) + len(component) - 1)]
    for j, q in enumerate(rows):
        if q:
            shift = VARIABLE + j
            for i, pol in enumerate(component):
                product[j+i] += q * pol(shift)
    return product


def integer_quotient(product, component):
    """Exact descending Ore division in the input variable n."""
    s = len(component) - 1
    if len(product) < len(component):
        raise ValueError("operator order below that of the right factor")
    residual = list(product)
    quotient = [fmpz_poly([]) for _ in range(len(product) - s)]
    for j in reversed(range(len(quotient))):
        shift = VARIABLE + j
        q, rem = divmod(residual[j+s], component[s](shift))
        if rem:
            raise ValueError(f"non-integral or non-polynomial quotient at shift {j}")
        quotient[j] = q
        if q:
            for i in range(s):
                residual[j+i] -= q * component[i](shift)
    if any(residual[:s]):
        raise ValueError("nonzero Ore remainder after division by L31")
    return quotient


def factor_digest(component):
    encoded = [[format(int(c), "x") for c in pol] for pol in component]
    return hashlib.sha256(json.dumps(encoded, separators=(",", ":")).encode("ascii")).hexdigest()


def write_operator(path, rows, right_factor=None):
    values = rectangular(rows)
    if str(path).endswith(".npy") or not Path(path).suffix:
        np.save(path, values)
    elif str(path).endswith(".json.gz"):
        encoded = [[format(c, "x") for c in row] for row in values]
        doc = {"format": "A264947-operator-hex-v1", "coefficients": encoded}
        if right_factor is not None:
            doc.update(format="A264947-quotient31-hex-v1", right_factor_sha256=factor_digest(right_factor))
        data = json.dumps(doc, separators=(",", ":")).encode("ascii")
        Path(path).write_bytes(gzip.compress(data, mtime=0))
    else:
        raise ValueError("operator output must end in .npy or .json.gz")


def load_operator(path, right_factor=None):
    if not str(path).endswith(".json.gz"):
        return np.load(path, allow_pickle=True)
    with gzip.open(path, "rt", encoding="ascii") as stream:
        doc = json.load(stream)
    form = "A264947-operator-hex-v1" if right_factor is None else "A264947-quotient31-hex-v1"
    if (doc.get("format") != form or
            (right_factor is not None and doc.get("right_factor_sha256") != factor_digest(right_factor))):
        raise ValueError("unknown certificate format or right factor mismatch")
    return np.array([[int(c, 16) for c in row] for row in doc["coefficients"]], dtype=object)


def check_product(product, rows, components):
    if integer_content(product) != 1 or product[-1].leading_coefficient() <= 0:
        raise ValueError("expected a primitive product with positive leading coefficient")
    # A primitive component stays nonzero over F_p[n][S] for every p.
    # Since this Ore ring is a domain, a primitive X also gives a primitive Y.
    for label, polys in (("X", rows), ("Y", product)):
        height = max(abs(int(c)).bit_length() for pol in polys for c in pol)
        print(f"{label}: order={len(polys)-1} degree={max(pol.degree() for pol in polys)} "
              f"coefficient_bits={height}", flush=True)
    print("verified 31 by Y = X L31 over the integers", flush=True)
    for label, polys in components.items():
        if label == "31":
            continue
        verify_component(product, polys, expected_factor_degree=EXPECTED[label][2])
        print(f"verified {label} over the integers", flush=True)


def certify(values, output, components, quotient_output=None, reference=None, canonical=False):
    rows = integer_rows(values)
    component = components["31"]
    content = integer_content(rows)
    if rows[-1].leading_coefficient() * component[-1].leading_coefficient() < 0:
        content = -content
    if canonical and content != 1:
        raise ValueError("published X must give a primitive product with positive leading coefficient")
    if content != 1:
        rows = [q // content for q in rows]
    product = ore_product(rows, component)
    if reference is not None and product != integer_rows(load_operator(reference)):
        raise ValueError("expanded product differs from reference Y")
    check_product(product, rows, components)
    if output:
        write_operator(output, product)
    if quotient_output:
        write_operator(quotient_output, rows, component)


def extract(path, output, components):
    product = integer_rows(load_operator(path))
    if integer_content(product) != 1 or product[-1].leading_coefficient() <= 0:
        raise ValueError("input Y must be primitive with positive leading coefficient")
    rows = integer_quotient(product, components["31"])
    check_product(product, rows, components)
    write_operator(output, rows, components["31"])


def lift(args, components):
    modulus = 1
    values = None
    for path in args.images:
        with np.load(path) as image:
            p, xs, shifts = int(image["p"]), image["X"], image["shifts"]
            count = int(image["order"]) - len(components["31"]) + 2
            if (not bool(image["canonical"]) or len(xs) != 1
                    or not np.array_equal(shifts, np.arange(count))):
                raise ValueError("lift requires full canonical quotient images")
            if math.gcd(modulus, p) != 1:
                raise ValueError(f"repeated or overlapping modulus {p}")
            if values is None:
                values = np.zeros(xs.shape[1:], dtype=object)
            if values.shape != xs.shape[1:]:
                raise ValueError("incompatible quotient arrays")
            residues = xs[0].astype(object) * (args.pivot % p)
            values += modulus * (((residues - values) * pow(modulus, -1, p)) % p)
            modulus *= p
    values[2*values > modulus] -= modulus
    print(f"centered quotient modulo {modulus.bit_length()} bits", flush=True)
    certify(values, args.output, components, quotient_output=args.quotient_out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest="mode", required=True)
    image = cmds.add_parser("project")
    image.add_argument("input")
    image.add_argument("output")
    image.add_argument("--max-order", type=int)
    image.add_argument("--edges", type=int)
    lifting = cmds.add_parser("lift")
    lifting.add_argument("output")
    lifting.add_argument("--pivot", required=True, type=int)
    lifting.add_argument("--quotient-out", help="write the certified primitive quotient (.json.gz or .npy)")
    lifting.add_argument("images", nargs="+")
    extraction = cmds.add_parser("extract", help="certify a primitive Y and export its exact quotient")
    extraction.add_argument("input")
    extraction.add_argument("output")
    exact = cmds.add_parser("certify")
    exact.add_argument("input")
    exact.add_argument("output", nargs="?", help="optional expanded primitive Y (.json.gz or .npy)")
    exact.add_argument("--compare-y", help="compare expanded coefficients to integer Y (.json.gz or trusted .npy)")
    args = parser.parse_args()
    components = load_components()
    if args.mode == "project":
        project(args, components["31"])
    elif args.mode == "lift":
        lift(args, components)
    elif args.mode == "extract":
        extract(args.input, args.output, components)
    else:
        certify(load_operator(args.input, components["31"]), args.output, components,
                reference=args.compare_y, canonical=args.input.endswith(".json.gz"))


if __name__ == "__main__":
    main()
