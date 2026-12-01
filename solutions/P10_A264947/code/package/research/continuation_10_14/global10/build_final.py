#!/usr/bin/env python3
"""Build the squarefree-characteristic scalar recurrence specification.

The primary formula uses a monic polynomial gcd and no unknown rank choice.
Auxiliary rank bounds and fixed epsilon-cofactor diagnostics are retained
separately; the full416-state characteristic polynomial is not expanded.
"""
import json,hashlib
from pathlib import Path
from combine import read_config,specification,rank_witness
from kernel_certificate import load_inputs,kernel_witness,reuse_exact_reports,exact_elementary_modes
P=Path(__file__).resolve().parent

def main():
 spec=specification(read_config(P/'components.json'));R=spec['state_dimension'];assert R==416
 witness=rank_witness(spec,7,1000000007);assert witness['rank_first_R_rows']==406
 kernel=load_inputs(P/'kernel_inputs.json');kernel['independence_witness']=kernel_witness(spec,kernel,7,1000000007)
 kernel['dimension']=kernel['independence_witness']['dimension'];assert kernel['dimension']==9
 kernel['exact_factor_checks']=reuse_exact_reports(spec,kernel);kernel['exact_mode_checks']=exact_elementary_modes(spec,kernel)
 kernel['status']='exact common-factor inclusions and constant determinant-one independence proof'
 assert kernel['independence_witness']['exact_constant_minor']['determinant']==1
 lower=witness['rank_first_R_rows'];upper=R-kernel['dimension'];assert (lower,upper)==(406,407)
 spec.update({'status':'proved nonzero scalar recurrence with explicit determinant, monic polynomial gcd, and matrix-polynomial formulas',
  'order':R,'valid_n':'n >= 1','rank_witness':witness,'kernel_certificate':kernel,
  'exact_symbolic_rank_lower_bound':lower,'exact_symbolic_rank_upper_bound':upper,
  'nu_candidates':[R+1-upper,R+1-lower],
  'nu_definition':'auxiliary cofactor formula only: 10 if [epsilon^10] det(epsilon I_417+W(n)W(n)^T) is nonzero in Z[n]; 11 otherwise',
  'coefficient_mode':'squarefree_characteristic',
  'characteristic_definition':'chi(z,n)=det(z I_417-G(n)), with G(n)=W(n)W(n)^T',
  'gcd_definition':'h(z,n) is the monic gcd of chi(z,n) and partial_z chi(z,n) in Q(n)[z]',
  'q_definition':'q(z,n)=chi(z,n)/(z*h(z,n)); the proof establishes q in Z[n,z] and q(0,n) nonzero',
  'p_definition':'p(n)=q(G(n),n)*e_416; p_l(n) is entry l for l=0,...,416',
  'recurrence':'sum_{l=0}^416 B(n)*[q(G(n),n)*e_416]_l*a(n+l)=0, for every n>=1',
  'degree_bound':spec['degree_bound_gram'],
  'degree_bound_using_proved_rank_upper_bound':(2*R*upper+R)*spec['component_degree_sum'],
  'last_coefficient_nonzero_reason':'q(G)/q(0) is a symmetric idempotent projection onto ker(G); semilinear Krylov closure gives a kernel vector with last coordinate1, so the last diagonal projection entry is a nonzero sum of squares',
  'expanded_scalar_coefficients_written':False,
  'numeric_nu_computed':False,
  'numeric_nu_not_needed_for_theorem':'the primary squarefree-characteristic formula does not use nu; nu is retained only to describe auxiliary cofactor checks',
  'generic_rank_warning':'the observed rank406 at several points is only a lower bound; the proof does not identify nu=11',
  'primary_proof':'../root/squarefree_global_recurrence10.md',
  'exact_expansion_algorithm':'symbolic_coefficients.py; implements the formula literally over exact integer polynomials',
  'full_characteristic_and_gcd_expansion_executed':False,
  'cofactor_diagnostics_are_primary_coefficient_evaluations':False,
  'verification_instructions':'python verify_global.py recurrence_spec.json --terms ../combinatorics10/terms_mod_1000000007.txt --output verification.json; add --exact-kernel to replay all integer factor checks'})
 (P/'recurrence_spec.json').write_text(json.dumps(spec,indent=2))
 (P/'kernel_certificate.json').write_text(json.dumps(kernel,indent=2))
 print(json.dumps({'target':spec['target'],'order':R,'degree_bound':spec['degree_bound'],'rank_bounds':[lower,upper],'nu_candidates':spec['nu_candidates'],'nonzero_minor_determinant':witness['nonzero_minor']['determinant_mod_prime'],'kernel_constant_minor':1},indent=2))

if __name__=='__main__':main()
