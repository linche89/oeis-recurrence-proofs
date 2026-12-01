#!/usr/bin/env python3
"""Independent exact integer certificate for the common recurrence factor."""
import json,subprocess,sys,time,hashlib,math
from pathlib import Path
P=Path(__file__).resolve().parent;B=P.parent
factor=P/'common_22_211_order4.json'
G=json.loads(factor.read_text())
lead=G['coefficients'][-1]
positive_shift=[sum(lead[k]*math.comb(k,j) for k in range(j,len(lead))) for j in range(len(lead))]
assert all(v>0 for v in positive_shift)
assert positive_shift==G['leading_positive_shift_coefficients']
exe=P/'verify_common_factor'
if not exe.exists() or exe.stat().st_mtime<(P/'verify_common_factor.cpp').stat().st_mtime:
 subprocess.run(['g++','-O3','-std=c++17',str(P/'verify_common_factor.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
results=[];tic=time.time()
for name,rel in [('22','spectral22/orbit22_recurrence_order12.json'),('211','combinatorics10/orbit211_recurrence_order145.json')]:
 fp=B/rel;L=json.loads(fp.read_text());lines=[f"{L['order']} {G['order']}"]
 for row in L['coefficients']+G['coefficients']:lines.append(str(len(row)-1)+' '+' '.join(map(str,row)))
 print('VERIFY',name,flush=True)
 run=subprocess.run([str(exe)],input='\n'.join(lines)+'\n',text=True,capture_output=True)
 print(run.stderr,end='',flush=True);print(run.stdout,end='',flush=True);assert run.returncode==0
 results.append({'component':name,'file':rel,'sha256':hashlib.sha256(fp.read_bytes()).hexdigest(),'exact_check':run.stdout.strip()})
out={'status':'all exact integer polynomial remainder checks passed','method':'common-denominator companion propagation over Z[n], independent of discovery','factor_order':G['order'],'factor_degree':G['degree'],'factor_coefficients':G['coefficients'],'inclusions':results,'leading_positive_for_n_at_least':1,'seconds':time.time()-tic}
(P/'common_22_211_verification.json').write_text(json.dumps(out,indent=2));print('ALL EXACT COMMON FACTOR CHECKS PASS',time.time()-tic,flush=True)

# Elementary shared solutions are checked directly in the original coefficient
# arrays. These checks are independent of the common-factor reconstruction.
def annihilates(cs, lam, poly):
 residue=[0]*(max(map(len,cs))+len(poly)-1)
 for j,c in enumerate(cs):
  shifted=[sum(poly[k]*math.comb(k,z)*j**(k-z) for k in range(z,len(poly))) for z in range(len(poly))]
  for a,x in enumerate(c):
   for z,v in enumerate(shifted):residue[a+z]+=x*v*lam**j
 return not any(residue)

sources={
 'G':'combinatorics10/common_22_211_order4.json',
 '22':'spectral22/orbit22_recurrence_order12.json',
 '211':'combinatorics10/orbit211_recurrence_order145.json',
 '31':'spectral31/orbit31_recurrence_order253.json',
}
modes=[{'lambda':3,'polynomial':[1],'components':['G','22','211']},
       {'lambda':-3,'polynomial':[1],'components':['211']},
       {'lambda':1,'polynomial':[45,29,36,16],'components':['G','22','211','31']}]
for mode in modes:
 for label in mode['components']:
  original=json.loads((B/sources[label]).read_text())
  assert annihilates(original['coefficients'],mode['lambda'],mode['polynomial'])
(P/'shared_elementary_modes.json').write_text(json.dumps({'status':'exact integer polynomial identities passed','convention':'lambda**n * sum polynomial[k]*n**k','sources':sources,'modes':modes},indent=2))
print('ALL ELEMENTARY SHARED MODE CHECKS PASS',flush=True)
