import sys, subprocess, os, flint
n = int(sys.argv[1]); q = 2**27; done = 0
while done < n:
    q -= 1
    if not flint.fmpz(q).is_prime(): continue
    if os.path.exists(f'op406_p{q}.npz') or q == 134217689: done += 1; continue
    r = subprocess.run([sys.executable, '-u', 'lclm_mod_p.py', str(q)], capture_output=True, text=True)
    ok = 'holdout full check bad = 0' in r.stdout and 'deg P406 = 7684' in r.stdout
    print(q, 'OK' if ok else 'FAIL', r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr[-300:], flush=True)
    done += 1
