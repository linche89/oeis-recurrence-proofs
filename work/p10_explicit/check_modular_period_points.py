"""Test a modular scalar recurrence on differential right ideals at ordinary points.

Success records evaluation identities only. Failure separates the scalar
sample fit from this sufficient four-telescoper verification criterion.
"""

import argparse
import json
from pathlib import Path
import sys

import numpy as np
from flint import nmod_poly


CODE = Path(__file__).resolve().parents[2] / 'solutions' / 'P10_A264947' / 'code' / 'independent'
sys.path.insert(0, str(CODE))
from verify_euler_candidate import DATA, SOURCES, primitive_euler


def check_component(candidate, component, p, point):
    order, degree = np.array(candidate.shape)-1
    if component == '1111':
        power = 1
        geometric = np.zeros(degree+1, dtype=np.int64)
        for row in candidate:
            geometric = (geometric + power*row) % p
            power = (-3*power) % p
        return not np.any(geometric)
    t = nmod_poly([0, 1],p)
    symbol = nmod_poly([],p)
    for j,row in enumerate(candidate):
        pj = nmod_poly(row.tolist(), p)
        symbol += pj.compose(t-j) * pow(point,int(order)-j,p)
    res = np.zeros(degree+1,dtype=np.int64)
    res[:len(symbol)] = [int(x) for x in symbol]
    original = json.loads((DATA / SOURCES[component] / f'orbit{component}_operator.json').read_text())
    base = primitive_euler(original['coefficients'])
    base_degree, width = len(base)-1, 1+max(f.degree() for f in base)
    powers = np.arange(width,dtype=np.int64)[:,None]
    coefficients = np.zeros((width,degree+1),dtype=np.int64)
    for k, f in enumerate(base):
        coefficients[:len(f),k] = [int(x)%p*pow(point,i,p)%p for i,x in enumerate(f)]
    inv = pow(int(np.sum(coefficients[:,base_degree])%p),-1,p)
    count = degree-base_degree+1
    shifts = np.zeros((count,degree+1),dtype=np.int64)
    for h in range(count):
        d = base_degree+h
        shifts[h,:d+1] = coefficients[:,:d+1].sum(axis=0) % p
        if h+1 < count:
            # theta t^w f(theta) = t^w (theta+w) f(theta).
            coefficients[:,1:d+2] = (coefficients[:,:d+1] + powers*coefficients[:,1:d+2]) % p
            coefficients[:,0] = coefficients[:,0]*powers[:,0] % p
    for h in reversed(range(count)):
        d = base_degree+h
        scale = int(res[d])*inv % p
        res[:d+1] = (res[:d+1] - scale*shifts[h,:d+1]) % p
    return not np.any(res)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file', type=Path, help='npz with prime and coefficients')
    parser.add_argument('--points', type=int, nargs='+', default=[5,7])
    args = parser.parse_args()
    with np.load(args.file,allow_pickle=False) as data:
        p, c = int(data['prime']), data['coefficients'].astype(np.int64)
    for mode in ['1111','4','22','211','31']:
        for point in args.points[:1] if mode=='1111' else args.points:
            try:
                ok = check_component(c,mode,p,point)
                print(f'{mode} point={point} modular_remainder_zero={ok}',flush=True)
            except ValueError as exc:
                if 'invertible' not in str(exc):
                    raise
                print(f'{mode} point={point} singular',flush=True)
