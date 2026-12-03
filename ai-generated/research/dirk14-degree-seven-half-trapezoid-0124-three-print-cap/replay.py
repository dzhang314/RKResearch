#!/usr/bin/env python3
"""Three actual old print compatibility and actual off decoder rank."""
import contextlib
from hashlib import sha256
import io
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path
import sympy as S
from flint import nmod_mat

here=Path(__file__).resolve().parent.parent
old="dirk14-degree-seven-half-trapezoid-0124-old"
for name,wanted in (
    (old,"4613aa4c949754259f8c75e8a2890fa4962468c7258120527c0b24396cc1a7ed"),
):
    path=here/name
    assert sha256((path/"SHA256SUMS").read_bytes()).hexdigest()==wanted
    for line in (path/"SHA256SUMS").read_text().splitlines():
        sh,file=line.split("  ")
        assert sha256((path/file).read_bytes()).hexdigest()==sh
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    orig=run_path(str(here/old/"replay.py"))
assert buf.getvalue()==(here/old/"expected.txt").read_text()
c,h,g=[orig[k]for k in ("c","h","g")]

p0=3203
rr=[212,575,1122,2082,2629,2992]
z=S.Symbol("X")
J=S.Poly(S.jacobi(6,1,1,2*z-1),z,modulus=p0).monic()
assert S.isprime(p0) and len(set(rr))==6 and 0 not in rr and 1 not in rr
assert J==S.Poly(S.prod(z-y for y in rr),z,modulus=p0)
def countold(P,rr):
    def mod(v):return int(v.p)*pow(int(v.q),-1,P)%P
    def iv(v):return pow(v%P,-1,P)
    c0,h0,g0=[list(map(mod,z[:9]))for z in (c,h,g)]
    def low(x,h,g):return [x**k%P for k in range(6)]+[h,x*h%P,x*x*h%P,g]
    V0=[low(x,h,g)for x,h,g in zip(c0,h0,g0,strict=True)]
    Fl=[(x**6%P,x**3*h%P,x*g%P)for x,h,g in zip(c0,h0,g0,strict=True)]
    def prim(C,x):
        return [sum(int(C[j,k])*x**(j+1)*iv(j+1)for j in range(6))%P for k in range(3)]
    traps=[];zeros=[];s=0
    for a0 in rr:
        dat={}
        for x0 in rr:
            if x0==a0:continue
            t=(1-x0)*iv(1-a0)%P
            SS=nmod_mat(V0+[low(t,0,0)],P)
            if not SS.det():
               traps.append((a0,x0,'pivot'))
               continue
            F=SS.inv()*nmod_mat(Fl+[(t**6%P,0,0)],P)
            T=prim(F,t)
            T[0]=(T[0]-t**7*iv(7))%P
            if not any(T):
               traps.append((a0,x0,'zero'))
            dat[x0]=(t,F,T)
        for x,y in permutations(dat,2):
            s+=1
            u,_,Tu=dat[x];v,Cv,Tv=dat[y]
            E=[(q-sum(int(Cv[j,k])*u**j for j in range(6)))%P
               for k,q in enumerate((u**6%P,0,0))]
            det=nmod_mat([Tu,Tv,E],P).det()
            if not det: zeros.append((a0,x,y))
    return s,traps,zeros
assert countold(p0,rr)==(120,[],[])
print("All 120 original second-old triple determinants are units together with their actual old square pivots.")

def rank_old(P,roots):
    I=lambda z:pow(z%P,-1,P)
    Conv=lambda z:int(z.p)*I(int(z.q))%P
    cs,hs,gs=[list(map(Conv,z[:9]))for z in (c,h,g)]
    def vv(z,h0,g0):
        return [z**j%P for j in range(8)]+[h0,z*h0%P,z*z*h0%P,g0]
    B0=[vv(a,b,e)for a,b,e in zip(cs,hs,gs,strict=True)]
    vals=[(a**3*b%P,a*e%P)for a,b,e in zip(cs,hs,gs,strict=True)]
    guards=[]
    for off in combinations(roots,2):
        rem=[x for x in roots if x not in off]
        for a in rem:
            app=[x for x in rem if x!=a]
            data=[(1-x)*I(1-a)%P for x in app]
            M=nmod_mat(B0+[vv(x,0,0)for x in data],P)
            assert M.det()!=0
            d=M.inv()*nmod_mat(vals+[(0,0)]*3,P)
            E=[[sum(int(d[j,k])*((1-x)*I(1-a)%P)**j for j in range(8))%P for k in (0,1)]
               for x in off]
            assert nmod_mat(E,P).det()!=0
            guards.append((off,a))
    return len(guards)
assert rank_old(p0,rr)==60
print("All 60 actual full-decoder and two-off size-seven minors are units.")
