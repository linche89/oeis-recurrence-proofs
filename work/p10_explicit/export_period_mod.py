"""Export a certified finite-field Mellin recurrence for a desingularized period.

    python export_period_mod.py 31 134217689 --degree 80 --order 20 --out period31.npz

The requested order bounds shift S; degree bounds the recurrence coefficients
in n (equivalently, the Euler differential order). The exported array P has
rows in ascending shift and columns in ascending n-power. The certificate
uses the actual type-specific differential operator, not a prefix of counts.
"""

import argparse
import json
import sys
from pathlib import Path
from time import perf_counter

import numpy as np
from flint import fmpz, nmod_mat, nmod_poly


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solutions/P10_A264947/code/independent"))
from desingularize_period import DATA, primitive_euler


def load_input(label, p):
    directory = {"31": "spectral31", "211": "combinatorics10"}[label]
    path = DATA / directory / f"orbit{label}_operator.json"
    literal = json.loads(path.read_text(encoding="utf-8"))["coefficients"]
    ordinary = [nmod_poly(list(map(int, row)), p) for row in literal]
    euler = [nmod_poly(list(map(int, row)), p) for row in primitive_euler(literal)]
    t = nmod_poly([0, 1], p)
    theta = [t*a.derivative() + (euler[i-1] if i else 0) for i, a in enumerate(euler)]
    theta.append(euler[-1])
    g = euler[-1]
    euler.append(t*0)
    for i, a in enumerate(euler):
        for j in range(i):
            g = g.gcd(a*theta[j] - euler[j]*theta[i])
    expected = {"31": (253,233), "211": (145,122)}[label]
    width = max(a.degree() for a in euler)
    if (width,g.degree()) != expected:
        raise ValueError("unexpected input degree or modular determinantal divisor")
    if not any(a.gcd(g).degree() == 0 for a in euler):
        raise ValueError("no modular unit pivot for adjacent desingularization")
    return ordinary, width, g


def dot_mod(vector, matrix, p):
    if len(vector) * (p-1)**2 < 2**63:
        return (vector @ matrix) % p
    # All input degrees are below 300 and p<2^31.
    lo, hi = vector % 32768, vector // 32768
    return ((lo @ matrix) % p + ((hi @ matrix) % p)*32768) % p


def fundamental_series(ordinary, center, length, p):
    """Taylor coefficients of a full solution basis at a nonzero ordinary point."""
    rank = len(ordinary)-1
    if length >= p:
        raise ValueError("Taylor expansion reaches the characteristic")
    shifted = [np.array(list(map(int, a(nmod_poly([center, 1], p)))), dtype=np.int64)
               for a in ordinary]
    if not shifted[-1].size or not shifted[-1][0] or not center % p:
        raise ValueError(f"singular Taylor center {center} in characteristic {p}")
    degrees = np.arange(length, dtype=np.int64)
    ff = np.ones((rank+1, length), dtype=np.int64)
    for j in range(1, rank+1):
        ff[j] = ff[j-1] * (degrees-j+1) % p
    y = np.zeros((length, rank), dtype=np.int64)
    y[:rank] = np.eye(rank, dtype=np.int64)
    weighted = np.zeros((rank+1, length, rank), dtype=np.int64)
    for index in range(length):
        if index >= rank:
            n = index-rank
            rhs = np.zeros(rank, dtype=np.int64)
            for j, coeff in enumerate(shifted):
                first = int(j == rank)
                end = min(n+1, len(coeff))
                if end > first:
                    source = weighted[j, n+j-end+1:n+j-first+1]
                    rhs += dot_mod(coeff[first:end][::-1], source, p)
            diagonal = int(shifted[-1][0])*int(ff[-1, index]) % p
            y[index] = (-pow(diagonal, -1, p) * (rhs % p)) % p
        weighted[:, index, :] = ff[:, index, None] * y[index] % p
    return y


def euler_series(ordinary, center, count, degree, p):
    y = fundamental_series(ordinary, center, count+degree, p)
    for j in range(degree+1):
        yield y[:count]
        if j < degree:
            n = np.arange(len(y)-1, dtype=np.int64)
            y = (n[:, None]*y[:-1] + ((center*(n+1)) % p)[:, None]*y[1:]) % p


def fit(ordinary, center, width, degree, p, count, expected_nullity=None):
    """Canonical solution of the truncated Hermite-Pade equations in (t-center)."""
    unknowns = (width+1)*(degree+1)
    rank = len(ordinary)-1
    equations = np.zeros((count, rank, width+1, degree+1), dtype=np.uint32)
    for j, derivative in enumerate(euler_series(ordinary, center, count, degree, p)):
        for m in range(width+1):
            equations[m:, :, m, j] = derivative[:count-m]
    matrix = nmod_mat(count*rank, unknowns, memoryview(equations.ravel()), p)
    del equations
    reduced, eqrank = matrix.rref()
    print(f"fit={count} Taylor coefficients x {rank} solutions, rank={eqrank}, "
          f"nullity={unknowns-eqrank}", flush=True)
    if expected_nullity is not None and unknowns-eqrank != expected_nullity:
        raise ArithmeticError("unexpected nullity of truncated Euler conditions")
    if eqrank == unknowns:
        return None
    pivots = []
    col = 0
    for i in range(eqrank):
        while not reduced[i,col]:
            col += 1
        pivots.append(col)
        col += 1
    free = min(set(range(unknowns)).difference(pivots))
    values = np.zeros(unknowns, dtype=np.int64)
    values[free] = 1
    for i, j in enumerate(pivots):
        values[j] = -int(reduced[i,free]) % p
    powers = values.reshape(width+1, degree+1)
    s = nmod_poly([-center,1], p)
    return [nmod_poly(a.tolist(), p)(s) for a in powers.T]


def verify(candidate, ordinary, divisor_degree, input_width, point, p):
    """A zero at this many Taylor orders proves exact differential divisibility.

    The right-division remainder coefficients are ratios of augmented minors
    of (L,theta L,...,theta^k L; P) by the triangular head minor. Every
    numerator minor contains the factor g^k: the triangular change to the
    polynomial rows L,B,theta B,...,theta^(k-1)B has determinant g^(-k),
    with B=(theta-c)L/g. Thus after removing g^k its degree is <=bound.
    At an ordinary nonzero point the matrix of the first r Euler derivatives
    of the solution basis is invertible over F_p[[t-point]] (up to the
    truncation used). The zero solution residuals therefore force the same
    orders of vanishing on each remainder coefficient.
    """
    degree = len(candidate)-1
    width = max(a.degree() for a in candidate)
    k = degree-(len(ordinary)-1)
    if k < 0 or width < 0:
        raise ValueError("candidate has invalid order or is zero")
    count = (k+1)*input_width - k*divisor_degree + width + 1
    if count <= 0:
        raise ArithmeticError("unexpected degree bound")
    shift = nmod_poly([point,1],p)
    residual = np.zeros((count, len(ordinary)-1), dtype=np.int64)
    for a, derivative in zip(candidate, euler_series(ordinary,point,count,degree,p)):
        for m, c in enumerate(a(shift)):
            if int(c):
                residual[m:] = (residual[m:] + int(c)*derivative[:count-m]) % p
    if residual.any():
        raise ValueError("candidate fails the differential right-divisibility certificate")
    print(f"verified at t={point}: all {len(ordinary)-1} solution residuals vanish "
          f"through Taylor degree {count-1}",flush=True)


def mellin(candidate, p):
    width = max(a.degree() for a in candidate)
    degree = len(candidate)-1
    result = np.zeros((width+1,degree+1), dtype=np.int64)
    for j in range(width+1):
        coeff = nmod_poly([int(a[width-j]) for a in candidate],p)
        translated = coeff(nmod_poly([j,1],p))
        data = list(map(int, translated))
        result[j,:len(data)] = data
    last = np.flatnonzero(result.ravel())[-1]
    scale = pow(int(result.flat[last]),-1,p)
    return result * scale % p, scale


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("component", choices=("31","211"))
    parser.add_argument("prime",type=int)
    parser.add_argument("--order",type=int)
    parser.add_argument("--degree",type=int)
    parser.add_argument("--fit-coeffs",type=int,help="initial Taylor truncation for fitting")
    parser.add_argument("--out",type=Path)
    parser.add_argument("--check",type=Path,help="replay the divisibility and Mellin checks on an existing export")
    args=parser.parse_args()
    p=args.prime
    if not 2 < p < 2**31 or not fmpz(p).is_prime():
        parser.error("need an odd prime below 2^31")
    ordinary, input_width, divisor = load_input(args.component, p)
    if args.check:
        if args.out or args.order is not None or args.degree is not None or args.fit_coeffs is not None:
            parser.error("check mode only takes the component, prime and input file")
        with np.load(args.check,allow_pickle=False) as data:
            if int(data["p"]) != p or str(data["component"]) != args.component:
                parser.error("saved prime or component does not match")
            coeffs = data["euler"]
            shift_rows = data["P"]
            point = int(data["check_center"])
        if (coeffs.ndim != 2 or not coeffs.size or not coeffs[-1].any() or
                any(a.dtype.kind not in "iu" or a.min()<0 or a.max()>=p
                    for a in (coeffs,shift_rows))):
            raise ValueError("invalid saved modular operator")
        candidate=[nmod_poly(row.tolist(),p) for row in coeffs]
        verify(candidate,ordinary,divisor.degree(),input_width,point,p)
        converted, scale = mellin(candidate,p)
        if scale != 1 or not np.array_equal(converted,shift_rows):
            raise ValueError("saved Mellin coefficients do not match")
        print("exact modular divisibility and all Mellin coordinates confirmed",flush=True)
        return
    r = len(ordinary)-1
    degree = args.degree if args.degree is not None else r+divisor.degree()
    width = args.order if args.order is not None else input_width-divisor.degree()
    if width < 0 or degree < r:
        parser.error("invalid requested order or degree")
    centers = [v for v in range(2,min(p,150)) if ordinary[-1](v) and divisor(v)]
    if len(centers)<2:
        raise ValueError("need two ordinary nonzero points")
    start=perf_counter()
    sufficient = (degree-r+1)*input_width - (degree-r)*divisor.degree() + width + 1
    count = args.fit_coeffs or 2*(((width+1)*(degree+1)+r-1)//r)+16
    if count < 1:
        parser.error("fit truncation must be positive")
    while True:
        count = min(count,sufficient)
        candidate=fit(ordinary,centers[0],width,degree,p,count)
        if candidate is None:
            print("no nonzero operator in this modular box")
            return
        while not candidate[-1]:
            candidate.pop()
        common = candidate[-1]
        for a in candidate:
            common = common.gcd(a)
        if common.degree() > 0:
            candidate = [a//common for a in candidate]
        try:
            verify(candidate,ordinary,divisor.degree(),input_width,centers[1],p)
            break
        except ValueError as err:
            if str(err) != "candidate fails the differential right-divisibility certificate" or count >= sufficient:
                raise
            print("additional Taylor conditions needed; doubling fit window", flush=True)
            count *= 2
    result, scale = mellin(candidate,p)
    if args.out:
        if args.out.exists() or args.out.suffix != ".npz":
            parser.error("output must be a new .npz")
        euler=np.zeros((len(candidate),result.shape[0]),dtype=np.int64)
        for j, a in enumerate(candidate):
            data=list(map(int,a))
            euler[j,:len(data)] = data
        with args.out.open("xb") as output:
            np.savez_compressed(output,p=p, P=result, euler=euler*scale%p,
                                component=args.component, fit_center=centers[0], check_center=centers[1])
    print(f"certified modular type {args.component}, shift order <= {len(result)-1}, "
          f"n-degree <= {len(candidate)-1}, elapsed={perf_counter()-start:.2f}s",flush=True)


if __name__=="__main__":
    main()
