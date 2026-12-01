#!/usr/bin/env python3
"""Independent exact computation of A264947(1..NMAX) (reviewer code, not package code).
Compiles count.cpp, runs it modulo 13 primes near 2^62, combines by CRT,
divides by 24, and compares with the OEIS b-file and with the package tables.
Usage: python code/independent/run_count.py [NMAX=80]   (about 30 s per prime on 32 cores)
"""
import os, shutil, subprocess, sys, tempfile
from pathlib import Path
from sympy import prevprime
from sympy.ntheory.modular import crt
HERE=Path(__file__).resolve().parent; CERT=HERE.parent.parent/'certificates'
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 80
ps=[]; p=2**62
for _ in range(13): p=prevprime(p); ps.append(p)
env=os.environ.copy(); gpp=shutil.which('g++'); env['PATH']=str(Path(gpp).parent)+os.pathsep+env['PATH']
with tempfile.TemporaryDirectory() as tmp:
    exe=Path(tmp)/'count'
    subprocess.run([gpp,'-O2','-fopenmp',str(HERE/'count.cpp'),'-o',str(exe)],check=True,env=env)
    vals={}
    for p in ps:
        out=subprocess.run([str(exe),str(p),str(NMAX)],capture_output=True,text=True,check=True,env=env).stdout
        for line in out.split('\n'):
            if line.strip(): n,v=map(int,line.split()); vals.setdefault(n,[]).append(v)
M=1
for p in ps: M*=p
a={}
for n in sorted(vals):
    r=int(crt(ps,vals[n])[0]); assert r<M//2 and r%24==0; a[n]=r//24
b={int(x.split()[0]):int(x.split()[1]) for x in open(CERT/'oeis_b264947.txt') if x.strip()}
print('OEIS b-file agreement:',sum(a[n]==b[n] for n in a if n in b),'of',sum(1 for n in a if n in b))
base=CERT/'research/continuation_10_14/combinatorics10'
for fn,p in [('terms_mod_1000000007.txt',10**9+7),('terms_mod_65521_extended.txt',65521)]:
    t={int(x.split()[0]):int(x.split()[1]) for x in open(base/fn) if x.strip()}
    bad=[n for n in a if a[n]%p!=t[n]]
    print(fn,'agreement for n=1..%d:'%NMAX,'PASS' if not bad else 'FAIL '+str(bad))
with open(HERE/'..'/'..'/'certificates'/'independent_a264947_n1_80_exact.txt','r') as f:
    ref={int(x.split()[0]):int(x.split()[1]) for x in f if x.strip()}
print('agreement with stored exact table:', all(a[n]==ref[n] for n in a if n in ref))
