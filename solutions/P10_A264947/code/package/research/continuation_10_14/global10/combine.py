"""Explicit scalar P-recurrence from supplied component P-recurrences.

The coefficient formulas use only fixed products, shifts, and determinants
of supplied integer polynomials. No value of the target sequence appears in
a coefficient. Modular evaluation is for replaying rank witnesses and
independent substitution diagnostics; it is not used to infer an identity.

Usage:
 python combine.py --config components.json --output recurrence_spec.json
 python combine.py --spec recurrence_spec.json --n 1 --prime 1000000007
"""
from __future__ import annotations
import argparse,hashlib,json,math,time
from pathlib import Path

def strip(p):
 p=list(p)
 while p and p[-1]==0:p.pop()
 return p

def poly_eval(p,n,mod=None):
 out=0
 if mod is None:
  for c in reversed(p):out=out*n+c
 else:
  for c in reversed(p):out=(out*n+c)%mod
 return out

def poly_mul(a,b):
 if not a or not b:return []
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return strip(c)

def component(raw,label,source=None,digest=None):
 polys=[strip(p) for p in raw['coefficients']]
 assert len(polys)>=2 and polys[-1] and all(isinstance(c,int) for p in polys for c in p)
 order=len(polys)-1;degree=max(map(len,polys))-1
 assert raw.get('order',order)==order
 assert raw.get('degree',degree)==degree
 result={'label':label,'order':order,'degree':degree,'coefficients':polys,'valid_n':'n >= 1'}
 if source:result['source']=source;result['source_sha256']=digest
 if raw.get('status'):result['source_status']=raw['status']
 return result

def read_config(path):
 data=json.loads(path.read_text());comps=[]
 for item in data['components']:
  if 'file' in item:
   p=(path.parent/item['file']).resolve();blob=p.read_bytes();raw=json.loads(blob)
   comps.append(component(raw,item['label'],item['file'],hashlib.sha256(blob).hexdigest()))
  else:comps.append(component(item,item['label']))
 return comps

def specification(comps):
 R=sum(c['order'] for c in comps);s=sum(c['degree'] for c in comps)
 offsets=[];j=0
 for c in comps:offsets.append(j);j+=c['order']
 D=[1]
 for c in comps:D=poly_mul(D,c['coefficients'][-1])
 return {'format':'explicit-determinant-p-recurrence-v1',
  'target':'A264947' if {c['label'] for c in comps}=={'4','31','22','211','1111'} else 'partial component sum only',
  'status':'exact coefficient construction; rank witness selects the displayed minor formula',
  'components':comps,'state_dimension':R,'component_degree_sum':s,'block_offsets':offsets,
  'D':D,'B_definition':{'operation':'product','factor':'D(n+s)','s_min':0,'s_max':R-1},
  'A_definition':{'operation':'block_diagonal','block_i':{'superdiagonal':'D(n)','last_row_j':'-c_i,j(n)*product_{h!=i} c_h,r_h(n)','other_entries':0}},
  'v_definition':'entry 1 at the first coordinate of each block, 0 elsewhere',
  'W_definition':{'rows':R+1,'columns':R,'row_l':'[product_{s=l}^{R-1} D(n+s)] v A(n+l-1)...A(n)','empty_products':'identity/1'},
  'coefficient_mode':'gram_adjugate',
  'gram_definition':'G(n)=W(n) W(n)^T',
  'nu_definition':'smallest exponent of epsilon having a nonzero polynomial coefficient in det(epsilon I_(R+1)+G(n))',
  'p_definition':'p_l(n)=[epsilon^(nu-1)] adj(epsilon I_(R+1)+G(n))_(l,R)',
  'recurrence':'sum_{l=0}^R B(n)*p_l(n)*a(n+l)=0, n>=1',
  'degree_bound_gram':(2*R*R+R)*s,
  'degree_bound_full_rank_minors':(R*R+R)*s,
  'construction_contains_target_sequence_values':False}

def evaluate_W(spec,n,p):
 """Evaluate the division-free integer-polynomial W, including at D zeros.
 Matrix rows are stored in the order of the fixed component state basis.
 """
 comps=spec['components'];R=spec['state_dimension'];assert p>2 and p*p<2**63
 cache=[];Ds=[]
 for shift in range(R):
  vals=[[poly_eval(poly,n+shift,p) for poly in c['coefficients']] for c in comps]
  leads=[v[-1] for v in vals];D=math.prod(leads)%p
  others=[math.prod(leads[:i]+leads[i+1:])%p for i in range(len(comps))]
  cache.append((vals,D,others));Ds.append(D)
 suffix=[1]*(R+1)
 for i in range(R-1,-1,-1):suffix[i]=suffix[i+1]*Ds[i]%p
 try:
  import numpy as np
  blocks=[np.eye(c['order'],dtype=np.int64) for c in comps]
  def firsts():return [int(v) for b in blocks for v in b[0]]
  W=[[suffix[0]*v%p for v in firsts()]]
  for step,(vals,D,others) in enumerate(cache):
   new=[]
   for idx,(c,Pold) in enumerate(zip(comps,blocks)):
    r=c['order'];Pnew=np.empty_like(Pold)
    if r>1:Pnew[:-1]=(Pold[1:]*D)%p
    last=np.zeros(r,dtype=np.int64)
    for j in range(r):
     factor=(-others[idx]*vals[idx][j])%p
     if factor:last=(last+factor*Pold[j])%p
    Pnew[-1]=last;new.append(Pnew)
   blocks=new;W.append([suffix[step+1]*v%p for v in firsts()])
 except ImportError:
  blocks=[[[int(i==j) for j in range(c['order'])] for i in range(c['order'])] for c in comps]
  def firsts():return [v for b in blocks for v in b[0]]
  W=[[suffix[0]*v%p for v in firsts()]]
  for step,(vals,D,others) in enumerate(cache):
   new=[]
   for idx,(c,Pold) in enumerate(zip(comps,blocks)):
    r=c['order'];Pnew=[[D*v%p for v in row] for row in Pold[1:]];last=[0]*r
    for j in range(r):
     factor=(-others[idx]*vals[idx][j])%p
     for k in range(r):last[k]=(last[k]+factor*Pold[j][k])%p
    Pnew.append(last);new.append(Pnew)
   blocks=new;W.append([suffix[step+1]*v%p for v in firsts()])
 return W,suffix[0],Ds

def eliminate(matrix,p):
 """RREF over F_p, with exact pivot-minor determinant and no floating point."""
 try:
  import numpy as np
  M=np.array(matrix,dtype=np.int64,copy=True);nr,nc=M.shape;row=0;pivots=[];det=1
  for col in range(nc):
   nz=np.flatnonzero(M[row:,col])
   if not len(nz):continue
   k=row+int(nz[0])
   if k!=row:M[[row,k]]=M[[k,row]];det=-det%p
   pivot=int(M[row,col]);det=det*pivot%p;M[row,col:]=(M[row,col:]*pow(pivot,p-2,p))%p
   for i in range(nr):
    if i!=row and M[i,col]:M[i,col:]=(M[i,col:]-int(M[i,col])*M[row,col:])%p
   pivots.append(col);row+=1
   if row==nr:break
  return M.tolist(),pivots,det
 except ImportError:
  M=[row[:] for row in matrix];nr=len(M);nc=len(M[0]);row=0;pivots=[];det=1
  for col in range(nc):
   k=next((i for i in range(row,nr) if M[i][col]%p),None)
   if k is None:continue
   if k!=row:M[row],M[k]=M[k],M[row];det=-det%p
   pivot=M[row][col]%p;det=det*pivot%p;inv=pow(pivot,p-2,p);M[row]=[v*inv%p for v in M[row]]
   for i in range(nr):
    if i!=row and M[i][col]:
     v=M[i][col];M[i]=[(a-v*b)%p for a,b in zip(M[i],M[row])]
   pivots.append(col);row+=1
   if row==nr:break
  return M,pivots,det

def maximal_minor_vector(W,p):
 """Signed maximal minors p_l=(-1)^(l+R)det(W with row l deleted).
 At a specialized point where rank(W)<R all these minors are zero.
 """
 R=len(W)-1;M=[list(col) for col in zip(*W)];red,pivots,det=eliminate(M,p)
 if len(pivots)<R:return [0]*(R+1),len(pivots),None
 free=next(i for i in range(R+1) if i not in set(pivots));v=[0]*(R+1);v[free]=1
 for i,col in enumerate(pivots):v[col]=-red[i][free]%p
 scale=det*((-1)**(free+R))%p
 return [scale*x%p for x in v],R,free

def rank_witness(spec,n,p):
 tic=time.monotonic();assert p>=3 and p%2 and all(p%d for d in range(3,math.isqrt(p)+1,2)), 'prime required';W,B,Ds=evaluate_W(spec,n,p);R=spec['state_dimension'];red,pivots,det=eliminate(W[:R],p)
 rank0=len(pivots);vec,rankall,free=maximal_minor_vector(W,p)
 assert all(sum(vec[l]*W[l][j] for l in range(R+1))%p==0 for j in range(R))
 if rank0==R:assert vec[-1]==det
 minor=rank_minor_certificate(W[:R],p)
 assert minor['size']==rank0 and minor['determinant_mod_prime']
 return {'n':n,'prime':p,'state_dimension':R,'leading_D_all_shifts_nonzero':all(Ds),'B_mod_prime':B,
  'rank_first_R_rows':rank0,'rank_all_R_plus_1_rows':rankall,
  'det_first_R_rows_mod_prime':det if rank0==R else 0,
  'last_minor_mod_prime':vec[-1],'free_kernel_coordinate':free,'nonzero_minor':minor,'seconds':round(time.monotonic()-tic,6)}

def rank_minor_certificate(M,p):
 """Give literal original row/column indices and a nonzero minor determinant.

 Rows are listed in selection order. With this order the determinant is the
 product of the forward-elimination pivots; swaps with unused rows introduce
 no extra sign into this selected minor.
 """
 import numpy as np
 A=np.array(M,dtype=np.int64,copy=True);nr,nc=A.shape;ids=list(range(nr));row=0;cols=[];prod=1
 for col in range(nc):
  nz=np.flatnonzero(A[row:,col])
  if not len(nz):continue
  k=row+int(nz[0])
  if k!=row:A[[row,k]]=A[[k,row]];ids[row],ids[k]=ids[k],ids[row]
  pivot=int(A[row,col]);prod=prod*pivot%p;A[row,col:]=(A[row,col:]*pow(pivot,p-2,p))%p
  for i in range(row+1,nr):
   if A[i,col]:A[i,col:]=(A[i,col:]-int(A[i,col])*A[row,col:])%p
  cols.append(col);row+=1
  if row==nr:break
 return {'size':row,'rows_in_order':ids[:row],'columns_in_order':cols,'determinant_mod_prime':prod}

def select_formula(spec,witness):
 R=spec['state_dimension'];out=dict(spec);out['rank_witness']=witness
 kernel=shared_geometric_kernel(spec,witness['prime']);m=kernel['dimension'];out['kernel_certificate']=kernel
 out['exact_rank_upper_bound']=R-m
 assert witness['rank_all_R_plus_1_rows']<=R-m
 if witness['rank_first_R_rows']==R and witness['det_first_R_rows_mod_prime']:
  assert not m
  out['coefficient_mode']='signed_maximal_minors';out['p_definition']='p_l(n)=(-1)^(l+R) det(W(n) with row l deleted)'
  out['proven_symbolic_rank']=R;out['degree_bound']=(R*R+R)*spec['component_degree_sum'];out['last_coefficient_nonzero_reason']='the supplied nonzero finite-field determinant witnesses a nonzero integer polynomial'
 else:
  out['degree_bound']=spec['degree_bound_gram'];out['observed_symbolic_rank_lower_bound']=witness['rank_all_R_plus_1_rows'];out['last_coefficient_nonzero_reason']='semilinear Krylov closure gives rank(W without last row)=rank(W); the selected principal Gram cofactor is a nonzero sum of squares'
  if witness['rank_all_R_plus_1_rows']==R-m:
   out['proven_symbolic_rank']=R-m;out['nu']=m+1
   out['p_definition']=f"p_l(n)=[epsilon^{m}] adj(epsilon I_({R+1})+W(n)W(n)^T)_(l,{R})"
   W,B,_=evaluate_W(spec,witness['n'],witness['prime']);v,gw=gram_cofactor_vector(W,R-m,witness['prime']);gw['B_times_last_cofactor']=B*v[-1]%witness['prime'];out['gram_witness']=gw
 return out

def evaluate_coefficients(spec,n,p):
 if spec['coefficient_mode']=='squarefree_characteristic':
  raise ValueError('The primary formula is evaluated exactly by symbolic_coefficients.py. Fixed modular cofactor diagnostics are a separate operation, not primary coefficient evaluation.')
 W,B,_=evaluate_W(spec,n,p)
 if spec['coefficient_mode']=='signed_maximal_minors':
  v,rank,_=maximal_minor_vector(W,p);info={'B':B,'rank':rank}
 else:
  assert 'proven_symbolic_rank' in spec,'The symbolic rank must be proved before this evaluation path is used.'
  v,info=gram_cofactor_vector(W,spec['proven_symbolic_rank'],p);info['B']=B;info['rank']=info['specialized_Gram_rank']
 return [(B*c)%p for c in v],info

def evaluate_fixed_adjugate_coefficient(spec,n,p,epsilon_power):
 """Evaluate a literal fixed epsilon coefficient for specialization checks.

 This is distinct from choosing the globally defined nu. It is valid here
 when the specialized Gram rank is at most R-epsilon_power; otherwise the
 fast lowest-coefficient formula is not applicable.
 """
 W,B,_=evaluate_W(spec,n,p);R=spec['state_dimension'];v,info=gram_cofactor_vector(W,R-epsilon_power,p)
 info.update({'B':B,'epsilon_power':epsilon_power,'meaning':'the fixed epsilon coefficient at this specialization; not a claim about global nu'})
 return [(B*c)%p for c in v],info

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--config');ap.add_argument('--spec');ap.add_argument('--output');ap.add_argument('--n',type=int,default=1);ap.add_argument('--prime',type=int,default=1000000007);args=ap.parse_args()
 if args.config:
  spec=specification(read_config(Path(args.config)));wit=rank_witness(spec,args.n,args.prime);spec=select_formula(spec,wit)
  if args.output:Path(args.output).write_text(json.dumps(spec,indent=2))
  print(json.dumps({'target':spec['target'],'mode':spec['coefficient_mode'],'degree_bound':spec['degree_bound'],'witness':wit},indent=2))
 elif args.spec:
  spec=json.loads(Path(args.spec).read_text());wit=rank_witness(spec,args.n,args.prime);print(json.dumps(wit,indent=2))
 else:ap.error('supply --config or --spec')

# The functions below also support a rank-deficient observable sum.  They are
# deliberately independent of any target-sequence terms.
def shared_geometric_kernel(spec,prime=1000000007):
 comps=spec['components'];R=spec['state_dimension'];offsets=spec['block_offsets'];out=[]
 for lam in [-81,-27,-9,-3,-1,1,3,9,27,81]:
  matches=[]
  for i,c in enumerate(comps):
   residual=[0]*(c['degree']+1);power=1
   for poly in c['coefficients']:
    for k,a in enumerate(poly):residual[k]+=a*power
    power*=lam
   if not any(residual):matches.append(i)
  if len(matches)>1:
   anchor=matches[0]
   for other in matches[1:]:
    vec=[0]*R
    for j in range(comps[anchor]['order']):vec[offsets[anchor]+j]=lam**j
    for j in range(comps[other]['order']):vec[offsets[other]+j]=-lam**j
    out.append({'eigenvalue':lam,'anchor':comps[anchor]['label'],'other':comps[other]['label'],'vector':vec})
 if out:
  Z=[[col['vector'][j]%prime for col in out] for j in range(R)];_,pivots,_=eliminate(Z,prime)
  # Retain only a certified independent subset, if the search produced any
  # redundant columns. Each retained column is an exact integer identity.
  out=[out[j] for j in pivots]
 return {'kind':'shared geometric component modes','columns':out,'dimension':len(out),'independence_prime':prime,'intertwining_identity':'A(n) z = D(n)*lambda*z and v*z=0, for every stored column'}

def verify_kernel_certificate(spec,cert):
 expected=shared_geometric_kernel(spec,cert['independence_prime'])
 assert expected==cert
 return len(cert['columns'])

def matmul_mod(A,B,p):
 try:
  import numpy as np
  aa=np.array(A,dtype=np.int64);bb=np.array(B,dtype=np.int64);assert aa.shape[1]==bb.shape[0]
  nr,nk=aa.shape;nc=bb.shape[1];out=np.zeros((nr,nc),dtype=np.int64)
  chunk=max(1,min(nk,((2**63-1)-(p-1))//((p-1)**2)))
  for j in range(0,nk,chunk):out=(out+aa[:,j:j+chunk]@bb[j:j+chunk,:])%p
  return out.tolist()
 except ImportError:
  return [[sum(a*b for a,b in zip(row,col))%p for col in zip(*B)] for row in A]

def determinant_mod(M,p):
 if not M:return 1
 _,pivots,det=eliminate(M,p)
 return det if len(pivots)==len(M) else 0

def adjugate_action(H,u,p):
 """Return adj(H)u for symmetric H, including singular H."""
 h=len(H)
 if h==1:return [u[0]%p]
 red,pivots,det=eliminate(H,p);r=len(pivots)
 if r==h:
  aug=[row+[v] for row,v in zip(H,u)];sol,ps,da=eliminate(aug,p);assert ps==list(range(h)) and da==det
  return [det*sol[i][-1]%p for i in range(h)]
 if r<h-1:return [0]*h
 free=next(i for i in range(h) if i not in pivots);z=[0]*h;z[free]=1
 for i,col in enumerate(pivots):z[col]=-red[i][free]%p
 inds=[i for i in range(h) if i!=free];minor=determinant_mod([[H[i][j] for j in inds] for i in inds],p)
 scalar=minor*sum(a*b for a,b in zip(z,u))%p
 return [scalar*v%p for v in z]

def gram_cofactor_vector(W,generic_rank,p):
 """Evaluate [epsilon^(N-r-1)]adj(epsilon I+W W^T)e_last.

    The Schur-complement formula uses only a principal nonsingular block,
    the small kernel Gram matrix, and exact finite-field elimination.
 """
 N=len(W);G=matmul_mod(W,[list(col) for col in zip(*W)],p);_,I,_=eliminate(G,p);r=len(I)
 assert r<=generic_rank
 if r<generic_rank:return [0]*N,{'specialized_Gram_rank':r,'kernel_dimension':N-r,'coefficient_zero_at_rank_drop':True}
 K=[j for j in range(N) if j not in I];nu=len(K);assert nu==N-generic_rank
 A=[[G[i][j] for j in I] for i in I];C=[[G[i][j] for j in K] for i in I]
 aug=[a+c for a,c in zip(A,C)];red,ps,detA=eliminate(aug,p);assert ps==list(range(r))
 Z=[[0]*nu for _ in range(N)]
 for i,orig in enumerate(I):Z[orig]=[(-red[i][r+j])%p for j in range(nu)]
 for j,orig in enumerate(K):Z[orig][j]=1
 H=matmul_mod([list(col) for col in zip(*Z)],Z,p);adju=adjugate_action(H,Z[-1],p)
 vector=[detA*sum(a*b for a,b in zip(row,adju))%p for row in Z]
 assert all(sum(vector[i]*W[i][j] for i in range(N))%p==0 for j in range(len(W[0])))
 return vector,{'specialized_Gram_rank':r,'kernel_dimension':nu,'principal_block_determinant':detA,'last_cofactor':vector[-1]}

if __name__=='__main__':main()
