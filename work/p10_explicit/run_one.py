import sys, subprocess, os
q = sys.argv[1]; K = sys.argv[2]
with open(f'double256_p{q}.log', 'w') as f:
    r = subprocess.run([sys.executable, '-u', 'double.py', f'op406_p{q}.npz', K, f'M256_p{q}.npz'], stdout=f, stderr=subprocess.STDOUT)
if r.returncode: sys.exit(1)
with open(f'canon256_p{q}.log', 'w') as f:
    r = subprocess.run([sys.executable, '-u', 'canon.py', f'M256_p{q}.npz', f'Y256_p{q}.npz'], stdout=f, stderr=subprocess.STDOUT)
if r.returncode: sys.exit(1)
for fn in (f'M256_p{q}.npz', f'op406_p{q}.npz'):
    try: os.remove(fn)
    except OSError: pass
