import sys, subprocess, sympy, time, json
k=int(sys.argv[1]); N=int(sys.argv[2]); bits=int(sys.argv[3])
ps=[]; p=2**61
while sum(x.bit_length()-1 for x in ps) < bits+10:
    p=sympy.prevprime(p); ps.append(p)
t=time.time()
out=subprocess.run(['./dp.exe',str(k),str(N)]+[str(x) for x in ps],capture_output=True,text=True,check=True).stdout
from sympy.ntheory.modular import crt
M=1
for x in ps: M*=x
vals=[]
for line in out.split('\n'):
    if not line.strip(): continue
    f=list(map(int,line.split()))
    r,_=crt(ps,f[1:]); vals.append(int(r))
json.dump(vals,open(f'dp_k{k}_N{N}.json','w'))
print('primes',len(ps),'time',time.time()-t, 'a(0..5)',vals[:6], 'maxbits', max(v.bit_length() for v in vals), 'modbits', M.bit_length())
