#!/usr/bin/env python3
"""Exact invariant-kernel certificates for the global companion construction.

Common right factors give paired copies of one scalar solution space. An
elementary mode gives rational output prefactors r_i(n) whose sum is zero,
with each lambda^n*r_i(n) satisfying its component recurrence. These data
involve only supplied integer polynomials, never target-sequence terms.
"""
from pathlib import Path
import argparse,hashlib,json,subprocess,time
from combine import poly_eval,strip,rank_minor_certificate,evaluate_W,matmul_mod
P=Path(__file__).resolve().parent;B=P.parent

def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def load_inputs(path):
 raw=json.loads(path.read_text());factors=[]
 for item in raw.get('common_factors',[]):
  if 'file' in item:
   fp=(path.parent/item['file']).resolve();g=json.loads(fp.read_text())
   entry={'source':item['file'],'source_sha256':digest(fp)}
  else:g=item;entry={}
  coeff=[strip(x) for x in g['coefficients']]
  entry.update({'labels':item['labels'],'order':len(coeff)-1,'degree':max(map(len,coeff))-1,'coefficients':coeff})
  if 'verification' in item:
   vp=(path.parent/item['verification']).resolve();report=json.loads(vp.read_text())
   assert report['factor_coefficients']==coeff
   entry['verification_source']=item['verification'];entry['verification_sha256']=digest(vp);entry['verification_report']=report
  assert len(entry['labels'])==2 and coeff[-1]
  factors.append(entry)
 modes=[]
 for item in raw.get('elementary_modes',[]):
  if 'file' in item:
   fp=(path.parent/item['file']).resolve();mode=json.loads(fp.read_text())
   mode={**mode,'source':item['file'],'source_sha256':digest(fp)}
  else:mode=item
  modes.append(mode)
 return {'kind':'paired common factors and rational elementary output modes','common_factors':factors,'elementary_modes':modes,
  'embedding_definition':'A common factor of order g contributes g columns: forward companion rows E_j(n) in its first member and -E_j(n) in its second member. An elementary mode contributes one column with block entries lambda^j*r_i(n+j).',
  'invariance_proof':'Each factor inclusion gives A Z=D Z(n+1) C_factor. Each elementary mode gives A z=D*lambda*z(n+1). Every column has v*z=0. Hence W Z=0 identically over Q(n).'}

def factor_rows(coeff,count,n,p):
 r=len(coeff)-1;rows=[[int(i==j) for j in range(r)] for i in range(r)]
 while len(rows)<count:
  k=len(rows)-r;c=[poly_eval(a,n+k,p) for a in coeff];assert c[-1],('factor leading zero',n+k)
  inv=pow(c[-1],p-2,p)
  rows.append([(-sum(c[j]*rows[k+j][a] for j in range(r))*inv)%p for a in range(r)])
 return rows[:count]

def evaluate_kernel(spec,cert,n,p):
 R=spec['state_dimension'];lookup={c['label']:(c,o) for c,o in zip(spec['components'],spec['block_offsets'])};cols=[]
 for factor in cert['common_factors']:
  labels=factor['labels'];g=factor['order'];count=max(lookup[x][0]['order'] for x in labels)
  rows=factor_rows(factor['coefficients'],count,n,p)
  current=[[0]*R for _ in range(g)]
  for sign,label in zip([1,-1],labels):
   c,o=lookup[label]
   for j in range(c['order']):
    for a in range(g):current[a][o+j]=sign*rows[j][a]%p
  cols.extend(current)
 for mode in cert['elementary_modes']:
  col=[0]*R;lam=mode['lambda']
  for entry in mode['outputs']:
   c,o=lookup[entry['label']];power=1
   for j in range(c['order']):
    den=poly_eval(entry['denominator'],n+j,p);assert den,('mode denominator zero',entry['label'],n+j)
    col[o+j]=power*poly_eval(entry['numerator'],n+j,p)*pow(den,p-2,p)%p
    power=power*lam%p
  cols.append(col)
 return [[col[j] for col in cols] for j in range(R)]

def kernel_witness(spec,cert,n,p):
 Z=evaluate_kernel(spec,cert,n,p);k=len(Z[0]);minor=rank_minor_certificate(Z,p);assert minor['size']==k
 W,_,_=evaluate_W(spec,n,p);product=matmul_mod(W,Z,p);assert not any(any(row) for row in product)
 result={'n':n,'prime':p,'dimension':k,'nonzero_minor':minor,'specialized_W_times_Z_zero':True}
 # For the final three paired factors, the selected rows use only initial
 # unit-vector rows, so their minor is literally a constant integer matrix.
 # Record this stronger proof whenever it applies.
 if not cert['elementary_modes']:
  row_lookup={o+j:(c['label'],j) for c,o in zip(spec['components'],spec['block_offsets']) for j in range(c['order'])}
  M=[];known=True
  for row in minor['rows_in_order']:
   label,j=row_lookup[row];values=[]
   for f in cert['common_factors']:
    g=f['order']
    if label not in f['labels']:values.extend([0]*g)
    elif j<g:
     sign=1 if label==f['labels'][0] else -1
     values.extend([sign*int(j==a) for a in range(g)])
    else:known=False;break
   if not known:break
   M.append([values[j] for j in minor['columns_in_order']])
  if known:
   from sympy import Matrix
   determinant=int(Matrix(M).det());assert determinant
   result['exact_constant_minor']={'rows_in_order':minor['rows_in_order'],'columns_in_order':minor['columns_in_order'],'matrix':M,'determinant':determinant}
 return result

def exact_factor_inclusions(spec,cert):
 src=B/'combinatorics10/verify_common_factor.cpp';exe=P/'verify_common_factor_exact'
 if not exe.exists() or exe.stat().st_mtime<src.stat().st_mtime:
  subprocess.run(['g++','-O3','-std=c++17',str(src),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
 lookup={c['label']:c for c in spec['components']};results=[]
 for factor in cert['common_factors']:
  for label in factor['labels']:
   c=lookup[label];lines=[f"{c['order']} {factor['order']}"]
   for row in c['coefficients']+factor['coefficients']:lines.append(str(len(row)-1)+' '+' '.join(map(str,row)))
   start=time.monotonic();run=subprocess.run([str(exe)],input='\n'.join(lines)+'\n',text=True,capture_output=True)
   print(run.stderr,end='',flush=True);print(run.stdout,end='',flush=True);assert run.returncode==0,(label,factor['labels'])
   results.append({'labels':factor['labels'],'member':label,'factor_order':factor['order'],'exact_integer_remainder':run.stdout.strip(),'seconds':time.monotonic()-start})
 return {'checker_source':'../combinatorics10/verify_common_factor.cpp','checker_sha256':digest(src),'inclusions':results}

def reuse_exact_reports(spec,cert):
 """Reuse completed integer checks only when every coefficient hash matches.

 This prevents a repeated expensive proof computation during assembly. The
 --exact option remains available to independently replay all identities.
 """
 lookup={c['label']:c for c in spec['components']};results=[]
 for factor in cert['common_factors']:
  if 'verification_report' in factor:
   report=factor['verification_report'];assert report['factor_coefficients']==factor['coefficients']
   checked={e['component']:e for e in report['inclusions']}
   for label in factor['labels']:
    assert checked[label]['sha256']==lookup[label]['source_sha256']
    assert checked[label]['exact_check'].startswith('PASS exact common-factor inclusion:')
    results.append({'labels':factor['labels'],'member':label,'source_report':factor['verification_source'],'source_report_sha256':factor['verification_sha256'],'verified_coefficient_hash':checked[label]['sha256']})
  else:
   # The only inline factor used in the final input is S+3. Its inclusion
   # can be replayed immediately as a literal integer polynomial identity.
   assert factor['coefficients']==[[3],[1]]
   for label in factor['labels']:
    c=lookup[label];out=[0]*(c['degree']+1);power=1
    for poly in c['coefficients']:
     for j,v in enumerate(poly):out[j]+=v*power
     power*=-3
    assert not any(out)
    results.append({'labels':factor['labels'],'member':label,'exact_check':'sum_j c_j(n)*(-3)^j is the zero integer polynomial'})
 return {'method':'matching completed exact factor certificates; inline S+3 identities replayed over Z[n]','inclusions':results}

def exact_elementary_modes(spec,cert):
 from sympy.polys.rings import ring
 from sympy.polys.domains import ZZ
 R,n=ring('n',ZZ);lookup={c['label']:c for c in spec['components']};results=[]
 def poly(a):return R.from_dict({(j,):int(v) for j,v in enumerate(a) if v})
 for mode in cert['elementary_modes']:
  entries=mode['outputs'];lam=mode['lambda'];ratios=[(poly(e['numerator']),poly(e['denominator'])) for e in entries]
  D=R.one
  for num,den in ratios:assert den;D=D.lcm(den)
  assert not sum((num*D.exquo(den) for num,den in ratios),R.zero),'The component outputs must sum identically to zero.'
  checks=[]
  for entry,(num,den) in zip(entries,ratios):
   c=lookup[entry['label']];r=c['order'];dens=[den.shift(j) for j in range(r+1)];common=R.one
   for d in dens:common=common.lcm(d)
   rem=R.zero;power=1
   for j,a in enumerate(c['coefficients']):
    rem+=power*poly(a)*num.shift(j)*common.exquo(dens[j]);power*=lam
   assert not rem,('Nonzero elementary-mode remainder',entry['label'])
   checks.append({'label':entry['label'],'common_denominator_degree':common.degree(),'result':'exact integer polynomial residual zero'})
  results.append({'lambda':lam,'output_sum':'exact rational identity zero','component_checks':checks})
 return results

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--spec',default=str(P/'recurrence_spec.json'));ap.add_argument('--inputs',default=str(P/'kernel_inputs.json'));ap.add_argument('--output',default=str(P/'kernel_certificate.json'));ap.add_argument('--n',type=int,default=7);ap.add_argument('--prime',type=int,default=1000000007);ap.add_argument('--exact',action='store_true');ap.add_argument('--reuse-exact-reports',action='store_true');args=ap.parse_args()
 spec=json.loads(Path(args.spec).read_text());cert=load_inputs(Path(args.inputs));cert['independence_witness']=kernel_witness(spec,cert,args.n,args.prime)
 cert['dimension']=cert['independence_witness']['dimension'];cert['exact_rank_upper_bound']=spec['state_dimension']-cert['dimension']
 if args.exact:
  cert['exact_factor_checks']=exact_factor_inclusions(spec,cert);cert['exact_mode_checks']=exact_elementary_modes(spec,cert)
  cert['status']='all exact factor inclusions and rational mode identities verified; kernel independence witnessed by a nonzero minor'
 elif args.reuse_exact_reports:
  cert['exact_factor_checks']=reuse_exact_reports(spec,cert);cert['exact_mode_checks']=exact_elementary_modes(spec,cert)
  cert['status']='exact factor inclusions matched to completed proof reports; inline identities and kernel independence replayed'
 else:cert['status']='input certificate assembled; run --exact to replay the exact polynomial identities'
 Path(args.output).write_text(json.dumps(cert,indent=2));print('KERNEL DIMENSION',cert['dimension'],'RANK UPPER',cert['exact_rank_upper_bound'],flush=True)
if __name__=='__main__':main()
