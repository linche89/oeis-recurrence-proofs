"""Check a compact inverse Mellin operator by Euler reduction over Z[t].

At an apparent factor G the denominator of each reduced jet retains only
one copy of G. Every division by G in this computation is tested exactly.
All coefficient lists use increasing Euler order or polynomial degree.
"""
import argparse
import json
from pathlib import Path
from time import perf_counter

from desingularize_period import DATA, T, ZERO, primitive_euler
from verify_euler_candidate import SOURCES, inverse_mellin, read_recurrence

CERT = Path(__file__).resolve().parents[2] / "certificates"
APPARENT_DEGREES = {"211":122, "31":233}

def delta(f):
    return T*f.derivative()

def load(label):
    literal = json.loads((DATA/SOURCES[label]/f"orbit{label}_operator.json").read_text())["coefficients"]
    base = primitive_euler(literal)
    compact = inverse_mellin(read_recurrence(CERT/"actual41_short"/f"compact{label}_primitive.json.gz"))
    D = list(base)+[ZERO]
    E = [delta(a)+(D[i-1] if i else ZERO) for i,a in enumerate(D)]
    G = base[-1]
    expected = APPARENT_DEGREES[label]
    for i in range(len(D)):
        for j in range(i):
            G = G.gcd(D[i]*E[j]-D[j]*E[i])
            if G.degree()==expected: break
        if G.degree()==expected: break
    if G.degree()!=expected: raise ValueError("unexpected apparent degree")
    G=G//G.content()
    S,rem=divmod(base[-1],G)
    if rem: raise ArithmeticError("G does not divide the leading row")
    return base,compact,G,S

def heights(polys):
    return max((f.height_bits() for f in polys), default=0)

def check(label,steps=None,report=10,printing=True):
    if steps is not None and steps < 1:
        raise ValueError('the number of jets must be positive')
    base,compact,G,S = load(label)
    d=len(base)-1
    size=len(compact)-d
    stop=size if steps is None else min(steps,size)
    # N represents theta^d modulo the differential equation, over G*S.
    N=[-a for a in base[:-1]]
    R=[compact[d]*n + base[-1]*compact[i] for i,n in enumerate(N)]
    SdG=S*delta(G)
    dS=delta(S)
    begin=perf_counter()
    if printing:
        print(f"{label}: Euler degrees {d},{len(compact)-1}, G/S degrees {G.degree()},{S.degree()}, heights {heights([G])},{heights([S])}",flush=True)
    for n in range(1,stop):
        last=N[-1]
        scaled=n*dS
        nxt=[]
        for i,a in enumerate(N):
            b=SdG*a+base[i]*last
            quotient,remainder=divmod(b,G)
            if remainder:
                raise ArithmeticError(f"apparent division failed at n={n}, column {i}")
            nxt.append(S*(delta(a)+(N[i-1] if i else ZERO))-scaled*a-quotient)
        N=nxt
        R=[S*r+compact[d+n]*a for r,a in zip(R,N)]
        if printing and report and (n%report==0 or n+1==stop):
            print(f"jet {n+1}/{size}, deg {max(f.degree() for f in N)}, max jet height {heights(N)}, state height {heights(R)}, seconds {perf_counter()-begin:.2f}",flush=True)
    if stop==size:
        if any(R): raise ArithmeticError("nonzero final right remainder")
        if printing: print(f"PASS {label}: {size-1} transitions; all {d} remainder polynomials vanish exactly",flush=True)
        return True
    if printing:
        print(f'Diagnostic prefix: {stop} of {size} jets checked; final remainder pending.')
    return False

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label",choices=list(APPARENT_DEGREES))
    parser.add_argument("--steps",type=int)
    parser.add_argument("--report",type=int,default=10)
    args=parser.parse_args()
    check(args.label,args.steps,args.report)
