#!/usr/bin/env python3
"""Literal exact expansion of the squarefree-characteristic recurrence.

This implements the finite formula using exact SymPy integer polynomials.
For the416-state input an expanded output can be extremely large; the JSON
formula and the proof are the compact deliverable. Small instances can be
expanded directly. No target-sequence values enter the construction.
"""
import argparse,json
from pathlib import Path
import sympy as s

def squarefree_kernel_column(W,n):
 """Return q(G)e_last, G=W W^T, q=rad(det(zI-G))/z."""
 z=s.Symbol('z');G=W*W.T;N=G.rows
 chi=s.Poly(G.charpoly(z).as_expr(),z,domain=s.QQ.frac_field(n))
 divisor=s.gcd(chi,chi.diff()).monic();psi=chi.exquo(divisor)
 q=psi.exquo(s.Poly(z,z,domain=chi.domain));assert q.TC()!=0
 # Gauss's lemma guarantees these rational-function coefficients are
 # actually integer polynomials. Check that property during expansion.
 coefficients=[s.Poly(q.nth(j),n,domain=s.ZZ).as_expr() for j in range(q.degree()+1)]
 e=s.zeros(N,1);e[-1]=1;v=coefficients[-1]*e
 for a in reversed(coefficients[:-1]):v=(G*v+a*e).applyfunc(s.expand)
 assert (G*v).applyfunc(s.expand)==s.zeros(N,1)
 return v,{'characteristic':chi.as_expr(),'monic_gcd':divisor.as_expr(),'q':q.as_expr(),'G':G}

def expand_recurrence(components):
 n=s.Symbol('n');R=sum(len(c['coefficients'])-1 for c in components)
 coeff=[[sum(s.Integer(v)*n**j for j,v in enumerate(a)) for a in c['coefficients']] for c in components]
 leads=[c[-1] for c in coeff];D=s.prod(leads);A=s.zeros(R);v=s.zeros(1,R);off=0
 for i,c in enumerate(coeff):
  r=len(c)-1;v[off]=1
  for j in range(r-1):A[off+j,off+j+1]=D
  other=s.prod(leads[:i]+leads[i+1:])
  for j in range(r):A[off+r-1,off+j]=-c[j]*other
  off+=r
 Ds=[s.expand(D.subs(n,n+j)) for j in range(R)];suffix=[s.Integer(1)]*(R+1)
 for j in range(R-1,-1,-1):suffix[j]=s.expand(suffix[j+1]*Ds[j])
 T=s.eye(R);rows=[suffix[0]*v]
 for j in range(R):
  T=(A.subs(n,n+j)*T).applyfunc(s.expand)
  rows.append((suffix[j+1]*v*T).applyfunc(s.expand))
 W=s.Matrix.vstack(*rows);column,data=squarefree_kernel_column(W,n)
 polys=[s.Poly(s.expand(suffix[0]*x),n,domain=s.ZZ) for x in column]
 assert polys[-1] and (W.T*column).applyfunc(s.expand)==s.zeros(R,1)
 arrays=[[int(poly.nth(j)) for j in range(poly.degree()+1)] if poly else [] for poly in polys]
 return {'format':'expanded-integer-p-recurrence','order':R,'degree':max(p.degree() for p in polys),'coefficient_convention':'ascending powers of n','coefficients':arrays,'valid_n':'n >= 1','source_formula':'B(n)*q(W W^T)e_last; q=rad(det(zI-W W^T))/z'}

def self_check():
 n=s.Symbol('n')
 # Distinct constant components, repeated identical components, and a
 # varying companion give three different rank/shift behaviors.
 cases=[([[[ -2],[1]],[[-3],[1]]],[6,-5,1]),([[[ -2],[1]],[[-2],[1]]],[8,16,-10]),([[[0,-1],[1]],[[-1,-1],[1]]],None)]
 for raw,expected in cases:
  out=expand_recurrence([{'coefficients':c} for c in raw])
  if expected is not None:assert out['coefficients']==[[v] for v in expected]
  else:assert out['coefficients']==[[0,1,1],[-2,-2],[1]]
 # A repeated nonzero Gram eigenvalue must be removed by the gcd, too.
 W=s.Matrix([[1,0],[0,1],[0,0]]);col,data=squarefree_kernel_column(W,n)
 assert s.expand(data['q']-(s.Symbol('z')-1))==0 and list(col)==[0,0,-1]
 print('PASS exact small expansions, varying shifts, and repeated nonzero Gram eigenvalues')

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--spec');ap.add_argument('--output');ap.add_argument('--self-check',action='store_true');args=ap.parse_args()
 if args.self_check:self_check();return
 if not args.spec or not args.output:ap.error('supply --spec and --output for an exact expansion, or --self-check')
 spec=json.loads(Path(args.spec).read_text());out=expand_recurrence(spec['components']);Path(args.output).write_text(json.dumps(out,indent=2))
 print('EXPANDED',out['order'],out['degree'])
if __name__=='__main__':main()
