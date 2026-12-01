#!/usr/bin/env python3
"""Exact integer right-factor inclusion checks for types211 and31.

The companion-propagation checker reduces each component operator modulo the
candidate order4 operator, clearing every denominator by its shifted leading
coefficient. A zero final integer polynomial vector is an exact certificate.
"""
import argparse,json,subprocess,time,hashlib
from pathlib import Path
P=Path(__file__).resolve().parent;B=P.parent
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--write-report',action='store_true',help='Write new proof reports; the default replay keeps existing formal files unchanged.');args=ap.parse_args()
 factor=P/'common_211_31_order4.json'
 already_formal=factor.exists()
 if not already_formal:factor=P/'common_211_31_order4_candidate.json'
 G=json.loads(factor.read_text());src=B/'combinatorics10/verify_common_factor.cpp'
 exe=P/'verify_common_factor_exact'
 if not exe.exists() or exe.stat().st_mtime<src.stat().st_mtime:
  subprocess.run(['g++','-O3','-std=c++17',str(src),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
 results=[];tic=time.time()
 for name,rel in [('211','combinatorics10/orbit211_recurrence_order145.json'),('31','spectral31/orbit31_recurrence_order253.json')]:
  fp=B/rel;L=json.loads(fp.read_text());lines=[f"{L['order']} {G['order']}"]
  for row in L['coefficients']+G['coefficients']:lines.append(str(len(row)-1)+' '+' '.join(map(str,row)))
  print('VERIFY',name,flush=True)
  run=subprocess.run([str(exe)],input='\n'.join(lines)+'\n',text=True,capture_output=True)
  print(run.stderr,end='',flush=True);print(run.stdout,end='',flush=True)
  assert run.returncode==0,'Nonzero exact remainder; the candidate has not been certified.'
  results.append({'component':name,'file':rel,'sha256':hashlib.sha256(fp.read_bytes()).hexdigest(),'exact_check':run.stdout.strip()})
 out={'status':'all exact integer polynomial remainder checks passed','method':'common-denominator companion propagation over Z[n]; independent of modular discovery','factor_order':G['order'],'factor_degree':G['degree'],'factor_coefficients':G['coefficients'],'inclusions':results,'checker_source':'../combinatorics10/verify_common_factor.cpp','checker_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'seconds':time.time()-tic}
 if args.write_report or not already_formal:(P/'common_211_31_verification.json').write_text(json.dumps(out,indent=2))
 formal={k:v for k,v in G.items() if k not in ['primes','stable_lifts']};formal['status']='proved common right factor over Q(n) by exact integer polynomial remainders';formal['verification']='common_211_31_verification.json'
 if args.write_report or not already_formal:(P/'common_211_31_order4.json').write_text(json.dumps(formal,indent=2))
 print('ALL EXACT COMMON FACTOR CHECKS PASS',time.time()-tic,flush=True)
if __name__=='__main__':main()
