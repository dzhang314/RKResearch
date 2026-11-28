#!/usr/bin/env python3
"""Small exact normalized-minor table for the dyadic anchor slices."""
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
def coc(c,dc,f,df,rec,y,dy):
    out=[[[0]*3 for _ in range(9)]for _ in range(4)]
    for j,k,l in product(range(4),range(9),range(3)):
        out[j][k][l]=sum(
            dy**j*comp_y * comb(i,k)*c**(i-k)*dc**k
            *comb(s,l)*f**(s-l)*df**l*O.coef[q][i][2-s if rec else s]
            for q in range(j,4)for i in range(k,9)for s in range(l,3)
            for comp_y in [comb(q,j)*y**(q-j)])
    return out
T=[]
def push(c,dc,f,df,rec,y,dy,e,expected):
    p=coc(c,dc,f,df,rec,y,dy)
    assert all(z%2**e==0 for aa in p for bb in aa for z in bb)
    su=[];coef=[]
    for t,u in product(range(2),repeat=2):
        z=tuple(sum((a//2**e)*t**k*u**l for k,L in enumerate(so)for l,a in enumerate(L))%2 for so in p)
        coef.append(z)
        su.append(sum(a*2**i for i,a in enumerate(z)))
    assert su==list(expected),(c,dc,f,df,rec,y,dy,e,su)
    T.append((c,dc,f,df,rec,y,dy,e,tuple(su)))
    return tuple(su)
def all_m(c,dc,f,df,e,b,rec=False,y=0,dy=1):
    return push(c,dc,f,df,rec,y,dy,e,(b,)*4)
for f,df,rec,e in ((0,2,True,2),(1,2,False,2),(2,4,False,4),(0,8,False,6)):
    all_m(8,16,f,df,e,1,rec)
print("v2(c)=3 f pole, odd, 2 mod4, or 0 mod8: unit constants after normalization")
cc=(8,24,40,56);ff=(4,12,20,28)
tab=[[1,14,1,15],[15,1,14,1],[1,15,1,14],[14,1,15,1]]
for ci,c in enumerate(cc):
    for fi,f in enumerate(ff):
        b=tab[ci][fi]
        all_m(c,64,f,32,8 if b==1 else 10,b)
print("v2(c)=3 remaining normalized masks by c mod64 and f mod32",tab)
# Remaining triple-root boxes. Mod2 mask 1 is degree zero and masks 2,3 degree one.
for c,f,e,vals in ((8,28,11,(1,1,1,1)),(24,4,12,(2,2,3,3)),
                   (40,12,12,(2,2,3,3)),(56,20,11,(1,1,1,1))):
    push(c,64,f,32,False,1,2,e,vals)
    print("all-odd outer roots, shift Y=1+2T",c,f,e,vals,flush=True)
all_m(1,2,0,2,0,1)
push(1,2,0,2,True,0,1,1,(2,3,2,3))
all_m(1,2,1,4,1,13)
all_m(1,2,3,4,1,12)
print("odd c, f even/pole/1 mod4 excluded; f=3 mod4 gives Y²(Y+1)")
# Supplement earlier (Delta/c²) pole-root gate for all odd c, preserving odd content.
c,f,r,t,v=S.symbols("c f R t v")
assert c==O.c and f==O.f
C=sum(P.as_expr()*r**j for j,P in enumerate(O.mn))
k=[S.Poly(C,f).nth(j)for j in range(3)]
D=S.Poly(k[1]**2-4*k[0]*k[2],c,r,domain=S.ZZ)
Q=D.exquo(S.Poly(c**2,c,r,domain=S.ZZ))
V=S.Poly(sum(int(a)*(1+2*t)**i*2**(6-j)*v**(6-j)
             for (i,j),a in Q.terms()),t,v,domain=S.ZZ)
assert all(z%16==0 for z in V.coeffs())
U=V.quo_ground(16)
assert all(U.eval({t:a,v:b})%8==3 for a,b in product(range(8),repeat=2))
rem=S.Poly.from_dict({e:int(z)%8 for e,z in U.terms() if int(z)%8},U.gens)
print("odd c, reciprocal R, normalize (Delta/c²) pole polynomial by 16:",rem.as_expr(),"pointwise residue3")
if A.emit:
    lit=lambda l:"#["+",".join(lit(x) if isinstance(x,(list,tuple)) else str(x) for x in l)+"]"
    z=(Path(__file__).with_name("portable-template.txt")).read_text()
    checks=[]
    for i,(c,dc,f,df,rec,y,dy,e,bs) in enumerate(T):
        test=f"check {c} {dc} {f} {df} {str(rec).lower()} {y} {dy} {e} {lit(bs)}"
        checks.append(f"theorem box{i:02d} : {test} = true := by decide +kernel")
        checks.append(f"#print axioms RKCert.ERK10OriginDyadicAnchors.box{i:02d}")
    A.emit.write_text(z.replace("$M",lit(O.coef)).replace("$CASES","\n".join(checks)))
