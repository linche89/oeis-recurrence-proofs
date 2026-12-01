"""Recover a degree-bounded modular multiple space from the formal right factor of P52.

Example:
    python lift_actual54_from52.py img52/c52_p2147483647.npz --terms terms52/a_p2147483647.npy --output V54_p2147483647.npz

All series are in t=1/n. The degree-41 top symbol and its coprime degree-11
cofactor determine a unique monic formal right factor. The shifted copies
of this factor have a unit triangular minor in the columns of shifts 41
through the requested order (14 columns at order 54). After reduction to the identity,
their polynomial coefficients, of degree <= D in t after scaling by t^D,
determine the remaining 41 coefficients. Vanishing above degree D becomes
a small block linear system. Finite precision can leave spurious rows;
check all rows on actual modular scalar terms and, when available, against
a separate polynomial right factor. Outputs use canon.py's RREF file
layout. A characteristic-zero annihilator needs a separate certificate.
"""

import argparse
from math import comb
from pathlib import Path
from time import perf_counter

import numpy as np
from flint import fmpz, fmpz_poly, nmod_mat, nmod_poly


def known_symbol():
    z = fmpz_poly([0,1])
    return ((z+1)*(z+9)*(z+12)*(z+24)*(z*z+74*z-3)*(z-81)*(z-6)
            *(z+27)**2*(2*z-3)**3*(z-3)**4*(z-9)**5*(z+3)**7
            *(z-1)**8*(z*z+18*z-27)**2)


def mod_dot(left, right, p):
    # For the precision used here each partial dot product fits signed int64.
    if len(left) * (1 << 16) * p >= 1 << 63:
        raise ArithmeticError("precision exceeds limb-product range")
    lo = (left & 65535) @ right % p
    hi = (left >> 16) @ right % p
    return (lo + (hi << 16)) % p


def series_array(poly, precision):
    data = np.zeros(precision, dtype=np.int64)
    values = [int(c) for c in poly.coeffs()[:precision]]
    data[:len(values)] = values
    return data


def translated_weights(shift, degree, p):
    # Coefficient at t^degree of (t/(1+shift*t))^ell, 1 <= ell < degree.
    return np.array([comb(degree-1, ell-1) * pow(-shift, degree-ell, p) % p
                     for ell in range(1, degree)], dtype=np.int64)


def hensel_right(coeffs, p, length, shifts):
    head = nmod_poly(coeffs[-1, ::-1].tolist(), p)
    if not head[0]:
        raise ValueError("highest shift must attain the degree of the operator")
    inv = head.inverse_series_trunc(length)
    a = np.array([series_array(nmod_poly(row[::-1].tolist(), p).mul_low(inv, length), length)
                  for row in coeffs], dtype=np.int64).T.copy()
    f = nmod_poly(list(map(int, known_symbol())), p)
    f *= pow(int(f.leading_coefficient()), -1, p)
    q, rem = divmod(nmod_poly(a[0].tolist(), p), f)
    g, u, _ = q.xgcd(f)
    if rem or not g.is_one() or f.degree() != 41:
        raise ValueError("the distinguished top-symbol factor must divide and be coprime to its cofactor")
    r, s = f.degree(), q.degree()
    P = np.zeros((length, r+1), dtype=np.int64)
    Q = np.zeros((length, s+1), dtype=np.int64)
    shifted = np.zeros((max(shifts, s)+1, length, r+1), dtype=np.int64)
    shifted[:,0] = P[0] = series_array(f, r+1)
    Q[0] = series_array(q, s+1)
    for k in range(1, length):
        e = a[k].copy()
        for i in range(len(shifted)):
            if i and k > 1:
                shifted[i,k] = mod_dot(translated_weights(i, k, p), P[1:k], p)
            if i <= s:
                # Q_k*F and q*P_k are the two unknown terms at this layer.
                v = Q[0,i] * shifted[i,k] % p
                if k > 1:
                    v = (v + mod_dot(Q[1:k,i], shifted[i,k-1:0:-1], p)) % p
                e[i:i+r+1] = (e[i:i+r+1] - v) % p
        e = nmod_poly(e.tolist(), p)
        pk = e*u % f
        qk, rem = divmod(e-q*pk, f)
        if rem or pk.degree() >= r or qk.degree() >= s:
            raise ArithmeticError("invalid monic Hensel layer")
        P[k], Q[k] = series_array(pk, r+1), series_array(qk, s+1)
        shifted[:,k] = (shifted[:,k] + P[k]) % p
    return shifted[:shifts+1]


def systematic_low(shifted, p):
    count, length, width = shifted.shape
    r = width-1
    result = []
    for i in range(count):
        row = [nmod_poly(shifted[i,:,j].tolist(), p) for j in range(width)]
        low = [row[j-i] if j>=i else nmod_poly([],p) for j in range(r)]
        for j in range(i):
            factor = row[r+j-i]
            low = [a - factor.mul_low(b,length) for a,b in zip(low,result[j])]
        result.append(low)
    return np.array([[series_array(poly,length) for poly in row] for row in result])


def bounded_rows(low, p, degree):
    k, r, length = low.shape
    shifts = np.arange(degree+1)
    layers = range(degree+1, length)
    eqs = np.zeros((len(layers)*r, k*(degree+1)), dtype=np.int64)
    for i in range(k):
        for b,n in enumerate(layers):
            eqs[b*r:(b+1)*r, i*(degree+1):(i+1)*(degree+1)] = low[i][:,n-shifts]
    ker, rank = nmod_mat(eqs.tolist(), p).nullspace()
    out = np.zeros((rank, r+k, degree+1), dtype=np.int64)
    for h in range(rank):
        H = np.array([int(ker[j,h]) for j in range(eqs.shape[1])],dtype=np.int64).reshape(k,degree+1)
        out[h,r:] = H[:,::-1]
        series = [nmod_poly(row.tolist(),p) for row in H]
        for j in range(r):
            v = nmod_poly([],p)
            for i, b in enumerate(series):
                v += b.mul_low(nmod_poly(low[i,j].tolist(),p), degree+1)
            out[h,j] = series_array(v, degree+1)[::-1]
    return out


def scalar_check(row, data, p):
    degree = row.shape[1]-1
    n = np.arange(4,len(data)-len(row)+1,dtype=np.int64)
    if not len(n):
        raise ValueError("no complete scalar test window")
    powers = np.ones((degree+1,len(n)),dtype=np.int64)
    for k in range(degree):
        powers[k+1] = powers[k]*n % p
    residual = np.zeros(len(n),dtype=np.int64)
    for j, poly in enumerate(row):
        residual = (residual + mod_dot(poly,powers,p)*data[n+j]) % p
    if residual.any():
        raise ValueError("nonzero scalar residual")
    return int(n[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path)
    parser.add_argument("--order",type=int,default=54)
    parser.add_argument("--degree",type=int,default=87)
    parser.add_argument("--layers",type=int,default=48)
    parser.add_argument("--terms",type=Path)
    parser.add_argument("--check-factor",type=Path,help="check the Ore right-factor identity for each fitted row")
    parser.add_argument("--output",type=Path,help="write a verified canon.py-compatible RREF archive")
    args = parser.parse_args()
    if not 41 <= args.order < 82 or args.degree<0 or args.layers<=0:
        parser.error("expected 41 <= order < 82, nonnegative degree and positive extra layers")
    if args.output and (not args.terms or args.output.exists() or args.output.suffix!=".npz"):
        parser.error("output requires term verification and a new file")
    with np.load(args.input,allow_pickle=False) as archive:
        if "Y" in archive:
            p, coeffs = int(archive["p"]),archive["Y"]
        else:
            p, coeffs = int(archive["prime"]),archive["coefficients"]
    if (not 3<p<2**31 or not fmpz(p).is_prime() or coeffs.shape!=(53,97)
            or coeffs.dtype.kind not in "ui" or coeffs.min()<0 or coeffs.max()>=p):
        raise ValueError("expected a prime-field (52,96) coefficient array with canonical residues")
    start=perf_counter()
    shifts=hensel_right(coeffs,p,args.degree+1+args.layers,args.order-41)
    low=systematic_low(shifts,p)
    out=bounded_rows(low,p,args.degree)
    print(f"p={p} order={args.order} degree={args.degree} rows={len(out)} layers={args.layers} basis_seconds={perf_counter()-start:.2f}",flush=True)
    if args.terms:
        if args.terms.suffix!=".npy":
            raise ValueError("expected a genuine scalar term array in .npy format")
        terms=np.load(args.terms,allow_pickle=False)
        if terms.ndim!=1 or not terms.size or terms.dtype.kind not in "ui" or terms.min()<0 or terms.max()>=p:
            raise ValueError("expected scalar residues in one integer array")
        terms=terms.astype(np.int64,copy=False)
        for row in out:
            last=scalar_check(row,terms,p)
        if len(out):
            print(f"scalar verification for every basis row through n={last}, total_seconds={perf_counter()-start:.2f}")
    if args.check_factor:
        from check_actual_right_factor import checked_quotient, read_operator
        factor_p, right = read_operator(args.check_factor)
        if factor_p != p:
            raise ValueError("prime differs from the supplied right factor")
        for row in out:
            checked_quotient([nmod_poly(v.tolist(),p) for v in row], right, p)
        print(f"exact modular Ore right division and multiplication passed for {len(out)} rows",flush=True)
    if args.output:
        if not len(out):
            raise ValueError("zero space cannot serve as an RREF archive")
        matrix = nmod_mat(out[:, ::-1, ::-1].reshape(len(out),-1).tolist(),p)
        reduced, rank = matrix.rref()
        if rank != len(out):
            raise ArithmeticError("dependent output rows")
        np.savez_compressed(args.output,p=p,D=args.degree,W=args.order+1,
                            R=np.array(reduced.tolist(),dtype=np.uint32))


if __name__=="__main__":
    main()
