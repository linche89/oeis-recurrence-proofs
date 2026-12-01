"""Create full order-41 images from a fixed snapshot of existing P52 files."""

import argparse
import json
from multiprocessing import Pool
import os
from pathlib import Path
from time import perf_counter

import numpy as np
from period41_image import extract


def one(job):
    source, target = job
    with np.load(source,allow_pickle=False) as z:
        p, y = int(z['p']), z['Y']
    errors = []
    for start in (1000,2000,5000):
        try:
            full, fit, hold = extract(p,y,start=start,count=2048)
        except (ValueError, ArithmeticError, ZeroDivisionError) as exc:
            errors.append(str(exc))
            continue
        if int(full[-1,-1]) != 1:
            raise ArithmeticError(f'unnormalized P41 for {p}')
        with target.with_suffix('.tmp').open('wb') as out:
            np.savez_compressed(out,p=p,Y=full.astype(np.uint32),start=start,fit=fit,hold=hold)
        target.with_suffix('.tmp').replace(target)
        return p,None
    return p,errors


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--workers',type=int,default=4)
    parser.add_argument('--limit',type=int)
    args=parser.parse_args()
    if os.name=='nt':
        import psutil
        psutil.Process().nice(psutil.BELOW_NORMAL_PRIORITY_CLASS)
    args.output.mkdir(parents=True,exist_ok=True)
    sources=sorted(args.input.glob('c52_p*.npz'))
    if args.limit is not None:
        sources=sources[:args.limit]
    jobs=[(path,args.output / path.name.replace('c52_','c41_')) for path in sources]
    jobs=[x for x in jobs if not x[1].exists()]
    t=perf_counter()
    print(f'snapshot={len(sources)} pending={len(jobs)} workers={args.workers}',flush=True)
    failed={}
    with Pool(args.workers) as pool:
        for i,(p,error) in enumerate(pool.imap_unordered(one,jobs),1):
            if error:
                failed[p]=error
                print(f'p={p} failed {error}',flush=True)
            if i%50==0 or i==len(jobs):
                print(f'{i}/{len(jobs)} failed={len(failed)} seconds={perf_counter()-t:.1f}',flush=True)
    if failed:
        print(json.dumps(failed))
