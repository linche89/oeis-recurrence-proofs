"""Pipeline: LCLM (NPROCS=6) -> doubling to K=256 (<=24 parallel) -> canonical Y; CRT every 10 new Y."""
import subprocess, os, sys, time, glob, flint
MAXJOBS = int(os.environ.get('MAXJOBS', '20')); K = 256
log = open('scheduler.log', 'a', buffering=1)
def say(*a): print(time.strftime('%H:%M:%S'), *a, file=log, flush=True)
def primes():
    q = 2**31
    while True:
        q -= 1
        if flint.fmpz(q).is_prime(): yield q
gen = primes(); jobs = {}; lclm = None; ndone = len(glob.glob('Y256_p*.npz')); last_crt = ndone
env6 = dict(os.environ, NPROCS=os.environ.get('LCLM_PROCS', '12'))
def start_double(q):
    jobs[q] = subprocess.Popen([sys.executable, 'run_one.py', str(q), str(K)])
import psutil
psutil.Process().nice(psutil.IDLE_PRIORITY_CLASS)   # children inherit idle priority
def external():
    # doubling processes not started by this scheduler (e.g. survivors of a previous scheduler)
    out = set()
    for pr in psutil.process_iter(['cmdline']):
        try: cl = pr.info['cmdline'] or []
        except Exception: continue
        if len(cl) > 3 and cl[-3].startswith('op406_p') and 'double.py' in ' '.join(cl):
            q0 = int(cl[-3][len('op406_p'):-4])
            if q0 not in jobs: out.add(q0)
    return out
ext = external()
resume = [int(f[len('op406_p'):-4]) for f in sorted(glob.glob('op406_p21*.npz'))]
resume = [q0 for q0 in resume if not os.path.exists(f'Y256_p{q0}.npz') and q0 not in ext]
say('restart: external running', len(ext), 'queued resumes', len(resume))
last_ext = time.time()
MIN_START_GB = float(os.environ.get('MIN_START_GB', '20')); PANIC_GB = float(os.environ.get('PANIC_GB', '6'))
def avail_gb(): return psutil.virtual_memory().available / 2**30
def mem_ok(): return avail_gb() > MIN_START_GB
while True:
    # LCLM producer
    if time.time() - last_ext > 60:
        ext = external(); last_ext = time.time()
    if avail_gb() < PANIC_GB:
        # kill the newest doubling (ours or external): least work lost; requeue its prime
        cands = []
        for pr in psutil.process_iter(['cmdline', 'create_time', 'name']):
            cl = pr.info['cmdline'] or []
            if pr.info['name'] == 'python.exe' and len(cl) > 3 and cl[-4].endswith('double.py'):
                cands.append((pr.info['create_time'], int(cl[-3][len('op406_p'):-4]), pr))
        if cands:
            _, qk, pr = max(cands)
            try:
                par = pr.parent(); pr.kill()
                if par and 'run_one.py' in ' '.join(par.cmdline()): par.kill()
            except Exception: pass
            jobs.pop(qk, None); ext.discard(qk); resume.insert(0, qk)
            say('LOW MEMORY', round(avail_gb(), 1), 'GB: killed and requeued', qk)
            time.sleep(10)
    if len(jobs) + len(ext) < MAXJOBS and resume and mem_ok():
        q0 = resume.pop(0)
        if os.path.exists(f'op406_p{q0}.npz') and not os.path.exists(f'Y256_p{q0}.npz'):
            start_double(q0); say('resumed doubling', q0)
    if lclm is None and not resume and len(jobs) + len(ext) < MAXJOBS and mem_ok():
        q = next(gen)
        while os.path.exists(f'Y256_p{q}.npz') or q in jobs or q in ext or os.path.exists(f'op406_p{q}.npz'): q = next(gen)
        lclm = (q, subprocess.Popen([sys.executable, '-u', 'lclm_mod_p.py', str(q)], env=env6,
                                    stdout=open(f'lclm_{q}.log', 'w'), stderr=subprocess.STDOUT))
    if lclm is not None and lclm[1].poll() is not None:
        q, pr = lclm; lclm = None
        txt = open(f'lclm_{q}.log').read()
        if pr.returncode == 0 and 'holdout full check bad = 0' in txt and 'deg P406 = 7684' in txt:
            start_double(q); say('LCLM ok, doubling started', q, 'running', len(jobs))
        else:
            say('LCLM FAILED', q)
    for q, pr in list(jobs.items()):
        if pr.poll() is not None:
            del jobs[q]
            if pr.returncode == 0 and os.path.exists(f'Y256_p{q}.npz'):
                ndone += 1; say('Y done', q, 'total', ndone)
            else:
                say('doubling FAILED', q)
    ndone = len(glob.glob('Y256_p*.npz'))
    if ndone - last_crt >= 10:
        last_crt = ndone
        r = subprocess.run([sys.executable, 'crt.py', '--holdout', '2', '--out', 'Yint.npy'], capture_output=True, text=True)
        say('CRT:', r.stdout.replace('\n', ' | '))
        if 'failed 0' in r.stdout and r.stdout.count(' 0 mismatches') == 2:
            say('RECONSTRUCTION COMPLETE'); break
    if os.path.exists('STOP'): say('STOP file found'); break
    time.sleep(5)
