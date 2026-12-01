"""Reconstruct the small type-211 component kernel from archived P52 images.

The output is a primitive candidate; exact right divisions are an independent
proof obligation. The three most recent selected primes are withheld.
"""

import argparse
import gzip
import json
import math
from pathlib import Path

import numpy as np
from flint import nmod_mat

from period41_image import compact_window, fundamental, image, inputs, interpolate, mod_dot, normalized_rows, standard_values
from period41_image import fifth_euler_rows, integer_prolongation, mellin
from verify661_local import fmpz_poly, load_components, verify_component


def residue(poly, p, original, fifth, origin=1000):
    order = len(poly)-1
    count = 190
    state = fundamental(standard_values(poly.tolist(),origin,count+180-order,p),p)
    conditions = []
    for operator in (original,fifth):
        op = np.zeros((len(operator),max(map(len,operator))),dtype=np.int64)
        for j,row in enumerate(operator):
            op[j,:len(row)] = [int(c)%p for c in row]
        conditions.append(image(p,origin,state[:len(op)+80],op))
    ns,dim = nmod_mat(np.vstack(conditions).tolist(),p).nullspace()
    if dim != 12:
        raise ArithmeticError(f"unexpected kernel dimension {dim} at p={p}")
    ker = np.array(ns.tolist(),dtype=np.int64)[:,:dim]
    short = mod_dot(state,ker,p)
    xs, rows = normalized_rows(short,p,origin,count,dim)
    out, _, _ = interpolate(xs,rows,p)
    if out.shape != (13,54) or out[-1,-1] != 1:
        raise ArithmeticError(f"unexpected kernel profile at p={p}")
    return out


def recover(residues):
    fit, hold = residues[:-3],residues[-3:]
    modulus = 1
    array = np.zeros(fit[0][1].shape,dtype=object)
    for p,vector in fit:
        array = array+modulus*((vector-array)*pow(modulus,-1,p)%p)
        modulus *= p
    rationals=[]
    for j,v in enumerate(array.flat):
        a,b,c,d=modulus,int(v),0,1
        while 2*b*b>modulus:
            q,r=divmod(a,b)
            a,b,c,d=b,r,d,c-q*d
        if not d or 2*d*d>modulus or math.gcd(b,d)!=1:
            return None
        if any((b-d*int(table.flat[j]))%p for p,table in hold):
            return None
        rationals.append((b,d))
    scale=math.lcm(*(d for b,d in rationals))
    val=np.array([b*(scale//d) for b,d in rationals],dtype=object).reshape(array.shape)
    content=math.gcd(*(int(c) for c in val.flat))
    return val//(content if val[-1,-1]>0 else -content)


def pair_residue(poly,p,orig,model,kind,origin=1000):
    from flint import nmod_poly
    old,cons=model['211']
    size,degree,samples={"K20":(20,162,410),"G211":(20,146,400),"Lambda":(28,285,710)}[kind]
    length=samples+120
    s211=compact_window([nmod_poly(row,p) for row in old],cons,origin,length,p,20)
    if kind=="G211":
        states=s211
    else:
        b=orig["22"]
        s22=fundamental(standard_values(b,origin,length-len(b)+1,p),p)
        states=np.column_stack((s22,s211))
        if kind=="K20":
            arr=image(p,origin,states[:len(poly)+100],poly)
            ns,dim=nmod_mat(arr.tolist(),p).nullspace()
            if dim!=24:
                raise ArithmeticError("unexpected period-kernel rank")
            states=mod_dot(states,np.array(ns.tolist(),dtype=np.int64)[:,:dim],p)
    xs,v=normalized_rows(states,p,origin,samples,size)
    out,_,_=interpolate(xs,v,p)
    if out.shape!=(size+1,degree+1) or out[-1,-1]!=1:
        raise ArithmeticError("unexpected period kernel profile")
    return out


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--directory",type=Path,default=Path(__file__).with_name("img52"))
    mode=ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--verify",type=Path,help="verify the recovered K12 over the integers")
    ap.add_argument("--p41",type=Path,default=Path(__file__).with_name("actual41_primitive.json.gz"))
    ap.add_argument("--max-primes",type=int,default=320)
    ap.add_argument("--kind",choices=["K12","K20","G211","Lambda"],default="K12",
                    help="modular component object to reconstruct")
    args=ap.parse_args()
    if args.verify:
        def read(path):
            with gzip.open(path,"rt",encoding="ascii") as archive:
                saved=json.load(archive)
            if saved.get("format")!="A264947-operator-hex-v1":
                raise ValueError("unrecognized integer artifact")
            return [fmpz_poly([int(a,16) for a in row]) for row in saved["coefficients"]]
        kernel=read(args.verify)
        if (len(kernel)-1,max(q.degree() for q in kernel))!=(12,53):
            raise ValueError("unexpected K12 dimensions")
        ops=[("L211",load_components()["211"]),("first",integer_prolongation("211")[0]),
             ("fifth",mellin(fifth_euler_rows())),("P41",read(args.p41))]
        for label,op in ops:
            while op and not op[-1]:
                op.pop()
            a=verify_component(op,kernel)
            print(f"K12 exactly right-divides {label}; endpoint degree={a}",flush=True)
        return
    if args.out.exists() or not args.out.name.endswith(".json.gz"):
        ap.error("choose new JSON.gz output")
    original,model=inputs()
    fifth=model["211"][1][-1]
    residues=[]
    for file in sorted(args.directory.glob("c52_p*.npz"),reverse=True):
        with np.load(file,allow_pickle=False) as a:
            p=int(a["p"])
            try:
                table=(residue(a["Y"],p,original["211"],fifth) if args.kind=="K12" else
                       pair_residue(a["Y"],p,original,model,args.kind))
            except (ValueError,ArithmeticError):
                continue
        residues.append((p,table))
        if len(residues) % 16==3 and len(residues)>=19:
            recovered=recover(residues)
            if recovered is not None:
                bits=max(abs(int(t)).bit_length() for t in recovered.flat)
                data={"format":"A264947-operator-hex-v1","order":recovered.shape[0]-1,
                      "degree":recovered.shape[1]-1,
                      "height_bits":bits,"coefficients":[[format(int(v),"x") for v in row] for row in recovered]}
                with args.out.open("xb") as out:
                    out.write(gzip.compress(json.dumps(data,separators=(",",":")).encode(),mtime=0))
                print(f"reconstructed candidate: fit={len(residues)-3} holdout=3 height_bits={bits}")
                return
        if len(residues)>=args.max_primes:
            break
    raise SystemExit("no reconstructed candidate")


if __name__=="__main__":
    main()
