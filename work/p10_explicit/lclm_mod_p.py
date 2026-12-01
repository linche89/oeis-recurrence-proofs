"""Compute the primitive order-406 LCLM mod p, normalized so that P_406 is monic.
usage: python lclm_mod_p.py p [K]  -> op406_p<p>.npz"""
import sys, subprocess, os, time
p = int(sys.argv[1]); K = int(sys.argv[2]) if len(sys.argv) > 2 else 17000
t = time.time()
here = os.path.dirname(os.path.abspath(__file__))
s = os.path.join(here, f's_{p}.npz')
subprocess.run([sys.executable, '-u', os.path.join(here, 'sample_big.py'), str(p), '1000', str(K), s[:-4]], check=True)
out = os.path.join(here, f'op406_p{p}.npz')
subprocess.run([sys.executable, '-u', os.path.join(here, 'recon.py'), s, str(K - 200), out], check=True)
os.remove(s)
print('done', p, '%.1fs' % (time.time() - t))
