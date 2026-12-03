#!/usr/bin/env python3
"""Original diffuse erased-fourth scalar and independent third-mark replay."""
import contextlib
from functools import lru_cache
from hashlib import sha256
import io
from itertools import permutations
from math import prod
from pathlib import Path
from runpy import run_path
import sympy as S
from flint import nmod_poly

here=Path(__file__).resolve().parent.parent
old="dirk14-degree-seven-five-shared-erased-fourth-cap"
for name,wanted in (
    (old,"9d120c76da6e2a8ffe1b3094129341a23da730ea8ea2d56cd32813114d601b02"),
    ("dirk14-degree-seven-two-off-repeated-exterior-erased-third-cap",
     "527e23acceed5eca295f3a15e5f598fb74dd88a4c5fdc58b476499d1b0349e10"),
    ("dirk14-degree-seven-two-off-repeated-exterior-all-live-cap",
     "e1c2e8517ce1e96d357181d7aca1f6bf271d85ccd34837873e521cddd96796e8"),
):
    path=here/name
    assert sha256((path/"SHA256SUMS").read_bytes()).hexdigest()==wanted
    for line in (path/"SHA256SUMS").read_text().splitlines():
        sh,file=line.split("  ")
        assert sha256((path/file).read_bytes()).hexdigest()==sh
buf=io.StringIO()
with contextlib.redirect_stdout(buf):
    src=run_path(str(here/old/"replay.py"))
assert buf.getvalue()==(here/old/"expected.txt").read_text()

def arithmetic(p,rr):
    oldout,fail,n,nz=src["scalar"](p,rr)
    assert not fail and n==len(oldout)==360 and not nz
    iv=lambda z:pow(z%p,-1,p)
    rootset=(0,1,*rr)
    measure={}
    for x in rootset:
        f=nmod_poly([1],p)
        for y in rootset:
            if y!=x:
                f*=nmod_poly([-y,1],p)
        measure[x]=sum(int(a)*iv(j+1)for j,a in enumerate(f.coeffs()))%p
    def affine(t,v,y,w,g):
        return (y+(g-t)*(w-y)*iv(v-t))%p
    def calc(k,l,b,ht,hu):
        k3s=3*iv(2)%p
        k3t=(1+k-k**3*(2-k)*iv(12)*ht)%p
        k3u=affine(1,k,k3s,k3t,l)
        k3b=affine(1,k,k3s,k3t,b)
        k4s=9*iv(5)%p
        k4t=((1+k)*k3t-k-k**4*(5-3*k)*iv(60)*ht)%p
        j4l=l**3*(-k*iv(6)+(1+k)*l*iv(12)-l*l*iv(20))%p
        c=(k+l+k*l)%p
        k4u=((1+k+l)*k3u-c-j4l*hu)%p
        nodes=(1,k,l);cf=(k4s,k4t,k4u)
        k4b=sum(n*prod((b-m)*iv(a-m)for m in nodes if m!=a)
                 for a,n in zip(nodes,cf,strict=True))%p
        return (k4b-(1+k+l)*k3b+c)%p,k3u
    @lru_cache(None)
    def basis(X):
        h=[]
        for x in X:
            P=nmod_poly([1],p)
            for a in X:
                if a!=x:
                    P*=nmod_poly([-a,1],p)
            h.append([int(a)*iv(int(P(x)))%p for a in P.coeffs()])
        return h
    def row(X,x,ds):
        return [(sum(a*x**(j+1)*iv(j+1)for j,a in enumerate(P))
                 +sum(a*P[j]for j,a in ds.items()))%p for P in basis(X)]
    dot=lambda a,b:sum(x*y for x,y in zip(a,b,strict=True))%p
    return oldout,measure,iv,affine,calc,row,dot

def run(p,rr):
    oldout,M,iv,A,ca,dr,dt=arithmetic(p,rr)
    groups={tag:[0,0]for tag in ('erase pair','erase shared')}
    def chk(s,t,u,z,uv,tag,free):
        k,l,b=t*iv(s)%p,u*iv(s)%p,z*iv(s)%p
        z0,_=ca(k,l,b,uv[0][0],uv[1][0])
        assert free==any(b for a,b in uv)
        if not free:
            assert z0
            groups[tag][0]+=1
            return
        z1,_=ca(k,l,b,uv[0][0]+uv[0][1],uv[1][0]+uv[1][1])
        w=(z1-z0)%p
        assert w
        c=-z0*iv(w)%p
        Ht,Hu=[(r+s*c)%p for r,s in uv]
        assert Ht and Hu
        rem,k3u=ca(k,l,b,Ht,Hu)
        assert rem==0
        Ht,Hu=iv(Ht),iv(Hu)
        row1=dr((0,1,k),k,{2:Ht})
        row2=dr((0,1,k,l),l,{2:Hu,3:Hu*k3u%p})
        f1=(dt(row2,[0,iv(6),Ht,Hu])-
            Hu*A(1,k,iv(2),dt(row1,[0,iv(6),Ht])*iv(Ht)%p,l))%p
        assert f1
        groups[tag][1]+=1
    for (off,a,c,d,f),(F1,F2) in oldout.items():
        L={1:0,a:0,c:M[c]*F1%p,d:M[d]*F2%p}
        assert L[c] and L[d] and L[c]!=L[d]
        for pair in off:
            r=next(x for x in off if x!=pair)
            for q in (c,d,f):
                B=[x for x in (1,a,c,d,f)if x!=q]
                K=lambda x:x*(x-q)*(x-r)%p
                z=pair  # Erased first off copy.
                for s,t,u in permutations(B,3):
                    scale=lambda x:6*K(s)*iv(K(x))%p
                    if q==f:
                        uv=[(scale(x),scale(x)*(L[s]-L[x])%p)for x in (t,u)]
                    elif f==s:
                        uv=[(0,scale(x)*(L[q]-L[x])%p)for x in (t,u)]
                    else:
                        uv=[(scale(x)*(L[q]-L[x])*iv(L[q]-L[s])%p,0) if x!=f else (0,1)for x in (t,u)]
                    chk(s,t,u,z,uv,'erase pair',q==f or f in (s,t,u))
                for z in (c,d,f):
                    if z==q or (z!=f and q!=f):continue
                    b=L[z if q==f else q]
                    BZ=[x for x in (1,a,c,d,f,pair)if x!=q and x!=z]
                    for s,t,u in permutations(BZ,3):
                        if s==pair:
                            uv=[(0,(b-L[x])*iv(K(x))%p)for x in (t,u)]
                        else:
                            uv=[(6*K(s)*iv(K(x))*(b-L[x])*iv(b-L[s])%p,0)if x!=pair else (0,1)for x in (t,u)]
                        chk(s,t,u,z,uv,'erase shared',pair in (s,t,u))
    return groups

p=3203
R=[212,575,1122,2082,2629,2992]
x=S.Symbol("X")
J=S.Poly(S.jacobi(6,1,1,2*x-1),x,modulus=p).monic()
assert S.isprime(p) and len(set(R))==6 and 0 not in R and 1 not in R
assert J==S.Poly(S.prod(x-y for y in R),x,modulus=p)
assert run(p,R)=={"erase pair":[8640,43200],"erase shared":[17280,51840]}
print("Erased first p copy: 8640 fixed scalar failures and 43200 true third marked failures.")
print("Erased shared singleton: 17280 fixed scalar failures and 51840 true third marked failures.")
