#!/usr/bin/env python3
"""Small exact normalized-minor table for the valuation-one dyadic anchor."""
from math import comb
from itertools import product
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
import argparse,sympy as S
arg=argparse.ArgumentParser()
arg.add_argument("moving_outer",type=Path)
arg.add_argument("--emit",type=Path)
A=arg.parse_args()
sp=spec_from_file_location("moving_outer",A.moving_outer/"replay.py")
O=module_from_spec(sp);sp.loader.exec_module(O)
def coc(c,dc,f,df,rec,ry,y,dy):
    out=[[[0]*3 for _ in range(9)]for _ in range(4)]
    for j,k,l in product(range(4),range(9),range(3)):
        out[j][k][l]=sum(
            dy**j*comp_y * comb(i,k)*c**(i-k)*dc**k
            *comb(s,l)*f**(s-l)*df**l*O.coef[3-q if ry else q][i][2-s if rec else s]
            for q in range(j,4)for i in range(k,9)for s in range(l,3)
            for comp_y in [comb(q,j)*y**(q-j)])
    return out
T=[]
def push(c,dc,f,df,rec,y,dy,e,expected,ry=False):
    p=coc(c,dc,f,df,rec,ry,y,dy)
    assert all(z%2**e==0 for aa in p for bb in aa for z in bb)
    su=[];coef=[]
    for t,u in product(range(2),repeat=2):
        z=tuple(sum((a//2**e)*t**k*u**l for k,L in enumerate(so)for l,a in enumerate(L))%2 for so in p)
        coef.append(z)
        su.append(sum(a*2**i for i,a in enumerate(z)))
    assert su==list(expected),(c,dc,f,df,rec,y,dy,e,su)
    T.append((c,dc,f,df,rec,ry,y,dy,e,tuple(su)))
    return tuple(su)
def all_m(c,dc,f,df,e,b,rec=False,y=0,dy=1,ry=False):
    return push(c,dc,f,df,rec,y,dy,e,(b,)*4,ry)
all_m(2,4,0,2,2,1)
all_m(2,4,0,2,3,1,y=0,dy=2,ry=True)
print("v2(c)=1 and even f: all polar roots, reverse Y→1/(2T) gives degree zero")
push(2,4,0,2,True,0,1,3,(15,14,14,15))
for c,v in ((2,0),(6,2)):
    push(c,8,v,4,True,1,2,4,(1,0,0,1))
    print("f pole, odd-root shift with mod8 c and mod4 1/f",c,v,"parity masks",1,0,0,1)
for c,v,w in ((2,4,(2,3,3,2)),(10,0,(2,3,3,2)),(6,6,(3,2,2,3)),(14,2,(3,2,2,3))):
    push(c,16,v,8,True,1,2,5,w)
    print("f pole residual refinement",c,v,"all degree one",w)
for c,f in ((2,3),(6,1)):
    all_m(c,8,f,4,3,1)
    all_m(c,8,f,4,5,1,dy=2,ry=True)
    print("odd f with mismatched f and c/2 mod4",c,f,"reverse Y shift has degree zero")
if A.emit:
    lit=lambda l:"#["+",".join(lit(x) if isinstance(x,(list,tuple)) else str(x) for x in l)+"]"
    z=(Path(__file__).with_name("val-one-template.txt")).read_text()
    checks=[]
    for i,(c,dc,f,df,rec,ry,y,dy,e,bs) in enumerate(T):
        test=f"check {c} {dc} {f} {df} {str(rec).lower()} {str(ry).lower()} {y} {dy} {e} {lit(bs)}"
        checks.append(f"theorem box{i:02d} : {test} = true := by decide +kernel")
        checks.append(f"#print axioms RKCert.ERK10OriginDyadicValOne.box{i:02d}")
    A.emit.write_text(z.replace("$M",lit(O.coef)).replace("$CASES","\n".join(checks)))
