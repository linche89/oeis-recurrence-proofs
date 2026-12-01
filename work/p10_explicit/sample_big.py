import sys, numpy as np, time, multiprocessing as mp
from sample import kernel_at, ORD
if __name__ == '__main__':
    p = int(sys.argv[1]); start = int(sys.argv[2]); K = int(sys.argv[3]); out = sys.argv[4]
    t = time.time(); xs = []; rows = []; bad = 0
    import os
    with mp.Pool(int(os.environ.get('NPROCS', '30'))) as pool:
        for n0, v in pool.imap(kernel_at, [(n0, p) for n0 in range(start, start+K)], chunksize=16):
            if isinstance(v, list): xs.append(n0); rows.append(np.array(v, dtype=np.int64))
            else: bad += 1
    np.savez(out, p=p, xs=np.array(xs, dtype=np.int64), vals=np.stack(rows))
    print('p', p, 'K', K, 'bad', bad, 'time %.1f' % (time.time()-t), flush=True)
