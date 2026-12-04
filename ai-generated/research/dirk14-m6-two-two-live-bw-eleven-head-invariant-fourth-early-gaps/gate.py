#!/usr/bin/env python3
"""Fixed formal-scale certificates in the four independent-pair branches."""
import importlib.util
from itertools import combinations, permutations
from os import environ, pathsep
from pathlib import Path
from sys import argv

mode=argv[1]
assert mode in ("fast","direct")
if mode=="fast":
    from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
here=Path(__file__).resolve().parent
roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
pins=[row.split("\t")[0] for row in (here/"PINNED.tsv").read_text().splitlines()[1:]]
def load(tag,suffix,fn):
    name=next(p for p in pins if p.endswith(suffix))
    path=next(r/name/fn for r in roots if (r/name/fn).is_file())
    sp=importlib.util.spec_from_file_location(tag,path)
    m=importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    return m
zg=load("zg","all-weighted-zero-g-early-gaps","data.py")
nz=load("nz","raw16-raw13-pure-scale-exclusion","common.py")

def nzval(a):return a!=0

def trim(a):
    a=list(a)
    while a and a[-1]==0: a.pop()
    return a
def mul(a,b):
    if not a or not b:return []
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):z[i+j]+=x*y
    return trim(z)
def add(a,b,m=1):
    c=[0]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,x in enumerate(b):c[i]+=m*x
    return trim(c)
def zz(a,p):return trim([x%p for x in a])
def idiv(a,b,p):
    a=zz(a,p);assert b
    h=pow(b[-1]%p,-1,p)
    q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        k=len(a)-len(b);c=a[-1]*h%p;q[k]=c
        for j,x in enumerate(b):a[k+j]=(a[k+j]-c*x)%p
        a=trim(a)
    return trim(q),a
def igcd(a,b,p):
    while b:a,b=b,idiv(a,b,p)[1]
    return a
def ev_int(poly,x,p):
    z=0
    for c in reversed(poly):z=(z*x+c)%p
    return z
class Field:
    def __init__(self,p,f):self.p=p;self.f=tuple(f)
    def __call__(self,v):
        if isinstance(v,Elem):
            assert v.K is self
            return v
        return Elem(self,[v] if isinstance(v,int) else v)
    def gen(self):return self([0,1])
class Elem:
    def __init__(self,K,a):self.K=K;self.a=tuple(idiv(list(a),K.f,K.p)[1])
    def __bool__(self):return bool(self.a)
    def __int__(self):
        assert len(self.a)<=1
        return self.a[0] if self.a else 0
    def __eq__(self,o):return self.a==self.K(o).a
    def __neg__(self):return self.K([-x for x in self.a])
    def __add__(self,o):return self.K(add(self.a,self.K(o).a))
    __radd__=__add__
    def __sub__(self,o):return self.K(add(self.a,self.K(o).a,-1))
    def __rsub__(self,o):return self.K(o)-self
    def __mul__(self,o):return self.K(mul(self.a,self.K(o).a))
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        a,z=self,self.K(1)
        while n:
            if n%2:z=z*a
            n//=2
            if n:a=a*a
        return z
    def __truediv__(self,o):
        b=self.K(o);assert b
        if len(b.a)==1:return self*pow(b.a[0],-1,self.K.p)
        bi=b**(self.K.p**(len(self.K.f)-1)-2)
        assert b*bi==1
        return self*bi
    def __rtruediv__(self,o):return self.K(o)/self
def make(p,f):
    return fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(f))) if mode=="fast" else Field(p,f)

def divfield(a,b,K):
    a=trim(a);b=trim(b)
    assert b
    q=[K(0)]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        j=len(a)-len(b); m=a[-1]/b[-1]; q[j]=m
        for k,v in enumerate(b):a[j+k]=a[j+k]-m*v
        a=trim(a)
    return trim(q),a
def factor_base(poly,p):
    poly=zz(poly,p);assert poly
    if mode=="fast":
        z=fmpz_mod_poly_ctx(p)(poly)
        return [([int(x) for x in f.coeffs()],n) for f,n in z.factor()[1]]
    assert len(poly)<=4
    out=[]
    for x in range(p):
        if ev_int(poly,x,p):continue
        f=[(-x)%p,1]
        k=0
        while len(poly)>1:
            q,r=idiv(poly,f,p)
            if r:break
            poly=q;k+=1
        assert k
        out.append((f,k))
    if len(poly)>1:
        a=pow(poly[-1],-1,p)
        out.append(([c*a%p for c in poly],1))
    return out
def prove_factors(poly,fs,p):
    poly=zz(poly,p)
    assert len(poly)==sum(len(f)-1 for f in fs)+1
    assert len({tuple(f) for f in fs})==len(fs)
    r=[poly[-1]]
    for f in fs:
        n=len(f)-1
        assert f[-1]==1 and n>0
        r=zz(mul(r,f),p)
        if mode=="fast":
            assert fmpz_mod_poly_ctx(p)(list(f)).is_irreducible()
        else:
            K=Field(p,f); x=K.gen(); xp=x
            for j in range(1,n+1):
                xp=xp**p
                if j<=n//2:assert len(igcd(list(f),list((xp-x).a),p))==1
            assert xp==x
    assert r==poly

def unit_resultant(A,B,da,db,K):
    A=trim(A);B=trim(B)
    assert max(len(A)-1-da,len(B)-1-db)==0
    if mode=="fast":
        S=fq_default_poly_ctx(K)
        assert S(A).gcd(S(B)).degree()==0
    else:
        O=K(0); Z=K(1)
        p=[O]*(da+1-len(A))+list(reversed(A))
        q=[O]*(db+1-len(B))+list(reversed(B))
        mat=[[O]*i+p+[O]*(db-1-i) for i in range(db)]
        mat += [[O]*i+q+[O]*(da-1-i) for i in range(da)]
        N=da+db
        det=Z
        for h in range(N):
            j=next((j for j in range(h,N) if mat[j][h]),None)
            assert j is not None
            if j!=h:
                mat[h],mat[j]=mat[j],mat[h]
                det=-det
            piv=mat[h][h];det=det*piv
            inv=Z/piv
            for j in range(h+1,N):
                if mat[j][h]:
                    c=mat[j][h]*inv
                    for k in range(h+1,N):mat[j][k]=mat[j][k]-c*mat[h][k]
        assert det


def mul_at(a,x,K):
    t=K(0)
    for c in reversed(a):t=t*x+c
    return t

def Fpoly(K,A,B):
    q,r=divfield(list(map(K,zg.DCO)),[A*B,-A-B,K(1)],K)
    assert not r and len(q)==5 and q[-1]==429
    return q

def fixed_checks(K,z,B,r,kind,Ar):
    maxmarks=2 if kind=="origin" else 1
    for a0,b0 in permutations(Ar,2):
        A,Bmark=K(a0),K(b0)
        t=1/r if kind=="origin" else A/r
        assert nzval(t)
        poly=Fpoly(K,A,Bmark)
        vals=[mul_at(poly,t*z0,K)/w for z0,w in zip(z,B,strict=True)]
        mark=[A,Bmark] if kind=="origin" else [Bmark]
        for n in range(min(maxmarks,len(z))+1):
            for js in combinations(range(len(z)),n):
                if any(t*z[j]!=mark[i] for i,j in enumerate(js)):continue
                vals0=[v for i,v in enumerate(vals) if i not in js]
                assert len(vals0)>=2 and any(v!=vals0[0] for v in vals0[1:])

def regular_checks(K,z,B,Ar):
    for a0,b0 in permutations(Ar,2):
        A,Bmark=K(a0),K(b0)
        poly=Fpoly(K,A,Bmark)
        forms=[[c*s**i/w for i,c in enumerate(poly)] for s,w in zip(z,B,strict=True)]
        ds=[[x-y for x,y in zip(f,forms[0],strict=True)] for f in forms[1:]]
        assert all(len(trim(v))==5 for v in ds)
        found=False
        for i,j in combinations(range(3),2):
            try:
                unit_resultant(ds[i],ds[j],4,4,K)
                found=True
                break
            except AssertionError:
                pass
        assert found
        for n in (1,2):
            for js in combinations(range(4),n):
                t=A/z[js[0]]
                if n==2 and t*z[js[1]]!=Bmark:continue
                vals=[mul_at(f,t,K) for i,f in enumerate(forms) if i not in js]
                assert any(v!=vals[0] for v in vals[1:])

def guards(z,B):
    assert all(map(nzval,z+B))
    assert all(a!=b for i,a in enumerate(z) for b in z[i+1:])

p=131; AR=[4,12,27,105,120,128]; XX=[21,25]
prove_factors(zg.DCO,[[(-a)%p,1] for a in AR],p)
prove_factors([3,-7,3],[[(-a)%p,1] for a in XX],p)
Uf={
 (2,21):[[59,94,1]],(2,25):[[64,1],[94,1]],
 (3,21):[[11,1],[104,1]],(3,25):[[13,1],[111,1]],
}
for ordinal in (2,3):
    counter=0
    for x0 in XX:
        fs=Uf[ordinal,x0]
        Q=[405*x0-180,-385*x0,30*x0+155] if ordinal==2 else [39*x0,-33*(x0+1),29]
        prove_factors(Q,fs,p)
        for f in fs:
            K=make(p,f);x,u=K(x0),K.gen();y=3*(x+1)/5
            z=[K(1),x,y,u]
            L=lambda z:z**4/4-(x+1)*z**3/3+x*z*z/2
            J=lambda z:z**5/5-(x+y+1)*z**4/4+(x+y+x*y)*z**3/3-x*y*z*z/2
            k=6*(x-1)**2/(5*(x-2)*(2*x-1))
            ratios=[K(1),L(x)/L(K(1)),L(y)/L(K(1)),J(u)/(L(K(1))*k*u)]
            guards(z,ratios)
            regular_checks(K,z,ratios,AR)
            j=ordinal-1
            zz_ext=[z[i] for i in range(4) if i!=j]
            rr=[ratios[i] for i in range(4) if i!=j]
            fixed_checks(K,zz_ext,rr,z[j],"origin",AR)
            fixed_checks(K,zz_ext,rr,z[j],"formal",AR)
            counter+=len(f)-1
    assert counter==4
print("Early literal units: both ordinal families, each with 120 geometric places under each of three scale laws, excluded.")

p=14759; AR=[1895,3410,4523,10237,11350,12865]; XX=[996,6736,7031]
prove_factors(zg.DCO,[[(-a)%p,1] for a in AR],p)
prove_factors(zg.H3,[[(-x)%p,1] for x in XX],p)
K=make(p,[0,1])
for x0 in XX:
    x=K(x0);y=(2*x*x-x+5)/5; V=(-306*x*x+917*x-585)/625
    guards([K(1),x,y],[K(1),V])
    fixed_checks(K,[K(1),y],[K(1),V],x,"origin",AR)
    fixed_checks(K,[K(1),y],[K(1),V],x,"formal",AR)
print("Independent pure before fourth: 90 geometric origin places and 90 formal places excluded.")

p=131;AR=[4,12,27,105,120,128]
Fs=[[113,1],[54,21,20,85,108,107,92,53,78,86,128,118,28,90,66,112,51,40,8,4,125,52,75,37,1]]
prove_factors(nz.f25(),Fs,p)
prove_factors(zg.RCO,zg.RAW13,p)
for f in Fs:
    K=make(p,f);x=K.gen()
    (_,x,y,u),(B1,Bx,By,Bu)=nz.profile(x)
    assert nzval(Bx);guards([K(1),x,y,u],[B1,By,Bu])
    for kind in ("formal","origin"):fixed_checks(K,[K(1),y,u],[B1,By,Bu],x,kind,AR)
for f in zg.RAW13:
    K=make(p,f)
    x,y,u,bs=zg.nodes13(K,K.gen())
    guards([K(1),x,y,u],bs)
    fixed_checks(K,[K(1),y,u],bs,x,"formal",AR)
print("Independent delayed pure: 360 zero-G formal places and 750 nonzero-G places for each fixed scale excluded.")
