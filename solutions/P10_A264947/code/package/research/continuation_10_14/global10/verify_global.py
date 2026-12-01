"""Replay a determinant recurrence's source structure, rank witness, and checks.
Usage: python verify_global.py spec.json [--terms bfile] [--output report.json]
All finite-field operations are exact. The proof for all n is in proof.md.
"""
import argparse,json,hashlib,time
from pathlib import Path
from combine import specification,rank_witness,evaluate_W,evaluate_coefficients,evaluate_fixed_adjugate_coefficient,poly_eval,determinant_mod,read_config
from kernel_certificate import load_inputs,kernel_witness,reuse_exact_reports,exact_factor_inclusions,exact_elementary_modes

def mathematical_payload(value):
 """Elapsed-time changes in replay reports do not alter their identities."""
 if isinstance(value,dict):return {k:mathematical_payload(v) for k,v in value.items() if k not in ['seconds','verification_sha256']}
 if isinstance(value,list):return [mathematical_payload(x) for x in value]
 return value

def verify_state_identity(spec,n,p):
 """An independent raw companion propagation checks the cleared W row order."""
 R=spec['state_dimension'];comps=spec['components'];W,B,_=evaluate_W(spec,n,p)
 initial=[((j+1)**3+17*(j+1)+3)%p for j in range(R)]
 states=[];offset=0
 for c in comps:states.append(initial[offset:offset+c['order']]);offset+=c['order']
 vals=[]
 for ell in range(R+1):
  vals.append(sum(state[0] for state in states)%p)
  if ell<R:
   new=[]
   for c,state in zip(comps,states):
    coeff=[poly_eval(poly,n+ell,p) for poly in c['coefficients']];assert coeff[-1]
    nxt=(-sum(coeff[j]*state[j] for j in range(c['order']))*pow(coeff[-1],p-2,p))%p
    new.append(state[1:]+[nxt])
   states=new
 for ell,row in enumerate(W):assert sum(a*b for a,b in zip(row,initial))%p==B*vals[ell]%p,ell
 return {'n':n,'prime':p,'checked_state_rows':R+1,'result':'PASS'}

def main():
 ap=argparse.ArgumentParser();ap.add_argument('spec');ap.add_argument('--terms');ap.add_argument('--output');ap.add_argument('--exact-kernel',action='store_true');args=ap.parse_args();p=Path(args.spec);spec=json.loads(p.read_text());tic=time.monotonic()
 rebuilt=specification(spec['components'])
 for key in ['target','state_dimension','component_degree_sum','block_offsets','D','A_definition','v_definition','W_definition','B_definition']:
  assert rebuilt[key]==spec[key],key
 w=spec['rank_witness'];replayed=rank_witness(spec,w['n'],w['prime'])
 for key in w:
  if key!='seconds':assert replayed[key]==w[key],key
 if spec['coefficient_mode']=='signed_maximal_minors':
  assert w['rank_first_R_rows']==spec['state_dimension'] and w['det_first_R_rows_mod_prime']
 else:assert spec['coefficient_mode'] in ['gram_adjugate','squarefree_characteristic']
 kernel_report=None
 if spec.get('kernel_certificate',{}).get('kind')=='paired common factors and rational elementary output modes':
  assert read_config(p.parent/'components.json')==spec['components'],'Source component hashes/coefficients changed.'
  kernel=spec['kernel_certificate'];fresh=load_inputs(p.parent/'kernel_inputs.json')
  for key in ['kind','common_factors','elementary_modes','embedding_definition','invariance_proof']:assert mathematical_payload(fresh[key])==mathematical_payload(kernel[key]),key
  kw=kernel['independence_witness'];assert kernel_witness(spec,kernel,kw['n'],kw['prime'])==kw
  assert kw['exact_constant_minor']['determinant']==1
  assert reuse_exact_reports(spec,kernel)==kernel['exact_factor_checks']
  assert exact_elementary_modes(spec,kernel)==kernel['exact_mode_checks']
  lower=w['nonzero_minor']['size'];upper=spec['state_dimension']-kernel['dimension']
  assert lower==spec['exact_symbolic_rank_lower_bound'] and upper==spec['exact_symbolic_rank_upper_bound']
  assert spec['nu_candidates']==list(range(spec['state_dimension']+1-upper,spec['state_dimension']+2-lower))
  W,_,_=evaluate_W(spec,w['n'],w['prime']);m=w['nonzero_minor'];minor=[[W[i][j] for j in m['columns_in_order']] for i in m['rows_in_order']]
  assert determinant_mod(minor,w['prime'])==m['determinant_mod_prime']
  kernel_report={'exact_independence':'constant 9 by 9 minor has determinant1','factor_proof_reports':'hash-matched exact integer checks','symbolic_rank_interval':[lower,upper],'nu_candidates':spec['nu_candidates'],'numeric_nu_computed':False}
  if args.exact_kernel:kernel_report['replayed_integer_factor_checks']=exact_factor_inclusions(spec,kernel)
 report={'spec_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'target':spec['target'],'structural_rebuild':'PASS','rank_witness':'PASS','state_identity':verify_state_identity(spec,w['n'],w['prime']),'definition_checks':[]}
 if kernel_report:report['kernel_and_rank_bounds']=kernel_report
 if spec['coefficient_mode']=='squarefree_characteristic':
  assert not spec['full_characteristic_and_gcd_expansion_executed']
  assert not spec['cofactor_diagnostics_are_primary_coefficient_evaluations']
  from symbolic_coefficients import self_check
  self_check()
  report['primary_formula']={'mode':'squarefree characteristic polynomial','proof':spec['primary_proof'],'exact_expansion_algorithm_small_checks':'PASS','full416_state_expansion_executed':False,'modular_cofactor_checks_are_primary_coefficient_evaluations':False}
 print('PASS input reconstruction, exact modular rank witness, cleared-state identity',round(time.monotonic()-tic,3),flush=True)
 if args.terms:
  assert spec['target']=='A264947','Definition checks require all five components.'
  tp=Path(args.terms);blob=tp.read_bytes();terms={int(a):int(b) for a,b in (line.split() for line in blob.decode().splitlines() if line.strip() and not line.startswith('#'))}
  prime=1000000007;R=spec['state_dimension'];report['definition_source_sha256']=hashlib.sha256(blob).hexdigest();report['definition_prime']=prime
  for n in [1,2,7,31,100]:
   if all(n+j in terms for j in range(R+1)):
    if spec['coefficient_mode'] in ['gram_adjugate','squarefree_characteristic'] and 'proven_symbolic_rank' not in spec:
     # Evaluate both possible branches of the literal finite definition.
     # At these stated points the lower epsilon coefficient is identically
     # zero after specialization; the upper one supplies the useful check.
     assert spec['nu_candidates']==[10,11]
     coeff,info=evaluate_fixed_adjugate_coefficient(spec,n,prime,10)
     assert info['specialized_Gram_rank']<=406
     residue=sum(c*terms[n+j] for j,c in enumerate(coeff))%prime;assert residue==0,(n,residue)
     check={'n':n,'last_n':n+R,'B_mod_prime':info['B'],'specialized_Gram_rank':info['specialized_Gram_rank'],
      'branches':[{'nu':10,'epsilon_power':9,'coefficient_vector_zero':True,'residual_mod_prime':0,'reason':'specialized Gram rank is below407'},
       {'nu':11,'epsilon_power':10,'coefficient_vector_nonzero':any(coeff),'last_coefficient_mod_prime':coeff[-1],'residual_mod_prime':residue,'coefficient_vector_mod_prime':coeff}],
      'interpretation':'auxiliary fixed-cofactor checks diagnose component assembly; they do not evaluate the primary squarefree-characteristic coefficients and do not prove nu=11'}
     report['definition_checks'].append(check)
     print('PASS both finite-definition branches',n,'through',n+R,'epsilon10 nonzero',any(coeff),round(time.monotonic()-tic,3),flush=True)
    else:
     coeff,info=evaluate_coefficients(spec,n,prime);residue=sum(c*terms[n+j] for j,c in enumerate(coeff))%prime
     assert residue==0,(n,residue)
     assert any(coeff),'A zero specialized cofactor vector gives no diagnostic information.'
     report['definition_checks'].append({'n':n,'last_n':n+R,'residual_mod_prime':residue,'coefficient_vector_nonzero':True,'last_coefficient_mod_prime':coeff[-1],'B_mod_prime':info['B'],'rank':info['rank']})
     print('PASS independent definition-term substitution',n,'through',n+R,round(time.monotonic()-tic,3),flush=True)
  assert report['definition_checks'],'No definition terms were available in range.'
 report['seconds']=round(time.monotonic()-tic,6)
 if args.output:Path(args.output).write_text(json.dumps(report,indent=2))
 print('ALL GLOBAL REPLAY CHECKS PASS',report['seconds'],flush=True)
if __name__=='__main__':main()
