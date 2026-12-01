"""Lift genuine modular scalar terms uniquely and evaluate P41 over the integers.

For each n>=1 the number of labelled four-row arrays is at most
(4*3**(n-1))**4. The free color action has size 24 on a balanced array.
Thus each nonnegative count a(n) is at most the integer part of that bound
divided by 24. Once the CRT product exceeds it, the canonical residue of
the count is its exact value. This checks a finite prefix independently
of any predicted continuation of the proposed recurrence.
"""

import argparse
import gzip
import hashlib
import json
from math import prod
from multiprocessing import Pool
from pathlib import Path
from time import perf_counter

import numpy as np
from flint import fmpz, fmpz_poly


HERE=Path(__file__).resolve().parent
EXACT=HERE.parents[1]/'solutions'/'P10_A264947'/'certificates'/'independent_a264947_n1_80_exact.txt'
POLYS=None


def max_count(n):
    return 1 if n==0 else (4*3**(n-1))**4//24


def canonical_trace_digest(files, last):
    """Hash decimal prime + LF + the first last+1 unsigned 32-bit LE residues, in order."""
    digest=hashlib.sha256()
    for p,path in files:
        trace=np.load(path,mmap_mode='r',allow_pickle=False)
        if trace.ndim!=1 or len(trace)<=last or trace.dtype.kind not in 'iu':
            raise ValueError(f'invalid or short residue trace {path}')
        values=trace[:last+1]
        if np.any(values<0) or np.any(values>=p) or p>=2**32:
            raise ValueError(f'noncanonical residue in {path}')
        digest.update((str(p)+'\n').encode('ascii'))
        digest.update(values.astype('<u4',copy=False).tobytes())
    return digest.hexdigest()


def reconstruct(files,need):
    stack=[]
    for p,path in files:
        z=np.load(path,allow_pickle=False)
        if z.ndim!=1 or z.size<need or z.dtype.kind not in 'iu' or np.any(z[:need]>=p) or np.any(z[:need]<0):
            raise ValueError(f'bad residues in {path}')
        value,mod=z[:need].astype(object),p
        level=0
        while stack and stack[-1][0]==level:
            _,y,q=stack.pop()
            value=y+q*((value-y)*pow(q,-1,mod)%mod)
            mod*=q;level+=1
        stack.append((level,value,mod))
    _,value,mod=stack[-1]
    for _,y,q in reversed(stack[:-1]):
        value=y+q*((value-y)*pow(q,-1,mod)%mod)
        mod*=q
    return value.tolist(),mod


def init_worker(path):
    global POLYS
    with gzip.open(path,'rt',encoding='ascii') as fp:obj=json.load(fp)
    if obj.get('format')!='A264947-operator-hex-v1': raise ValueError('unknown signed-hex format')
    POLYS=[fmpz_poly([int(s,16) for s in row]) for row in obj['coefficients']]
    if len(POLYS)!=42 or max(row.degree() for row in POLYS)!=844: raise ValueError('wrong order or degree')


def check_chunk(arg):
    start,vals=arg
    vals=[fmpz(v) for v in vals]
    for i in range(len(vals)-41):
        n=start+i
        if sum((q(n)*vals[i+j] for j,q in enumerate(POLYS)),fmpz(0)):
            raise ArithmeticError(f'nonzero exact residual at n={n}')
    return len(vals)-41


def check_integer_roots(path):
    init_worker(path)
    n=fmpz_poly([0,1]);offset=5000
    for j,want,sign in ((0,[0,1],-1),(41,[],1)):
        q=POLYS[j]
        if not all(sign*v>0 for v in q(n+offset)) or [k for k in range(offset) if not q(k)]!=want:
            raise ArithmeticError(f'nonnegative-integer root check failed for shift {j}')
    print('exact nonnegative integer roots: shift 0=[0,1], shift 41=[]',flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('terms',type=Path,help='directory containing genuine a_p*.npy traces')
    parser.add_argument('candidate',type=Path,help='portable signed-hex integer candidate .json.gz')
    parser.add_argument('--extra',type=Path,action='append',default=[],help='additional isolated genuine trace directory')
    parser.add_argument('--last',type=int,default=6997,help='upper limit for exact term recovery')
    parser.add_argument('--workers',type=int,default=4)
    parser.add_argument('--manifest',type=Path,help='write reproducible prime list, hashes and exact term digest')
    parser.add_argument('--replay',type=Path,help='use precisely the primes and hashes in an existing manifest')
    parser.add_argument('--trace-list',type=Path,help='JSON list of selected a_p*.npy paths instead of directory discovery')
    args=parser.parse_args();t=perf_counter()
    replay=json.loads(args.replay.read_text()) if args.replay else None
    available={}
    selected=(map(Path,json.loads(args.trace_list.read_text())) if args.trace_list else
              (path for folder in [args.terms]+args.extra for path in folder.glob('a_p*.npy')))
    for path in selected:
        p=int(path.stem[3:])
        if p in available:raise ValueError(f'duplicate input prime {p}')
        available[p]=path
    paths=[available[p] for p in replay['primes']] if replay else sorted(available.values(),key=lambda path:path.name)
    files=[(int(path.stem[3:]),path) for path in paths]
    ps=[p for p,_ in files]
    if len(set(ps))!=len(ps) or not all(fmpz(p).is_prime() for p in ps): raise ValueError('need distinct primes')
    M=prod(ps);limit=min(args.last,min(len(np.load(path,mmap_mode='r',allow_pickle=False))-1 for _,path in files))
    if replay: limit=min(limit,replay['last_term'])
    lo,hi=0,limit+1
    while hi-lo>1:
        mid=(hi+lo)//2
        if max_count(mid)<M:lo=mid
        else:hi=mid
    last=lo
    if last<80:raise ValueError('insufficient modulus or available terms')
    print(f'primes={len(ps)} modulus_bits={M.bit_length()} exact_n=0..{last}',flush=True)
    values,m=reconstruct(files,last+1)
    upper=256
    for i,v in enumerate(values):
        if v<0 or v>(upper//24 if i else 1):raise ArithmeticError(f'reconstructed value out of counting range at n={i}')
        if i:upper*=81
    if m!=M or values[0]!=1:raise ArithmeticError('CRT or empty object mismatch')
    for line in EXACT.read_text().splitlines():
        n,v=map(int,line.split())
        if values[n]!=v:raise ArithmeticError(f'independent exact prefix mismatch at {n}')
    digest=hashlib.sha256(''.join(format(v,'x')+'\n' for v in values).encode('ascii')).hexdigest()
    print(f'CRT seconds={perf_counter()-t:.2f} exact-prefix SHA256={digest}',flush=True)
    check_integer_roots(args.candidate)
    chunks=[(s,values[s:min(s+128+41,len(values))]) for s in range(0,last-40,128)]
    with Pool(args.workers,initializer=init_worker,initargs=(args.candidate,)) as pool:
        checked=sum(pool.imap_unordered(check_chunk,chunks))
    if checked!=last-40:raise ArithmeticError('not all exact residuals were covered')
    def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
    form=replay['format'] if replay else 'A264947-exact-prefix-v2'
    record={'format':form,'last_term':last,'last_residual':last-41,
            'prime_count':len(ps),'modulus_bits':M.bit_length(),'primes':ps,
            'candidate_sha256':sha(args.candidate),'exact_prefix_sha256':digest}
    if form=='A264947-exact-prefix-v1':
        record['input_digest']=hashlib.sha256(''.join(sha(path)+'\n' for _,path in files).encode()).hexdigest()
    elif form=='A264947-exact-prefix-v2':
        record['canonical_trace_sha256']=canonical_trace_digest(files,last)
    else:
        raise ValueError('unknown trace manifest format')
    if replay and record!=replay:raise ArithmeticError('manifest or exact-term checksum mismatch')
    if args.manifest:args.manifest.write_text(json.dumps(record,separators=(',',':'))+'\n')
    print(f'full integer checks n=0..{last-41}, indices={checked} seconds={perf_counter()-t:.2f}',flush=True)


if __name__=='__main__':main()
