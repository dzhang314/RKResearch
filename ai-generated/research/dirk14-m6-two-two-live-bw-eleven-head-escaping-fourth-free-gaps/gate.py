#!/usr/bin/env python3
"""Actual free scales on the eleven-head constant denominator band."""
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

from math import isqrt
assert all(all(p%d for d in range(2,isqrt(p)+1)) for p in (1361,14759))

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

def three_exteriors(K,z,R,roots):
    """Exactly three genuinely measured exterior samples, some possibly marked."""
    guards(z,R)
    assert len(z)==3
    for aa,bb in permutations(roots,2):
        A,B=K(aa),K(bb)
        F=Fpoly(K,A,B)
        values=[[c*s**i/w for i,c in enumerate(F)] for s,w in zip(z,R,strict=True)]
        q,r=[trim([x-y for x,y in zip(values[0],row,strict=True)]) for row in values[1:]]
        assert len(q)==5 or len(r)==5
        unit_resultant(q,r,len(q)-1,len(r)-1,K)
        for i in range(3):
            t=A/z[i]
            v=[mul_at(values[j],t,K) for j in range(3) if i!=j]
            assert v[0]!=v[1]
        for i,j in combinations(range(3),2):
            assert A*z[j]!=B*z[i]

p=1361
roots=[228,425,610,752,937,1134]
prove_factors(zg.DCO,[[(-a)%p,1] for a in roots],p)
XX=[671,1146]
prove_factors([3,-7,3],[[(-a)%p,1] for a in XX],p)
Uf={
 (2,671):[[790,1202,1]],(2,1146):[[1310,656,1]],
 (3,671):[[1016,1],[472,1]],(3,1146):[[595,1],[681,1]],
}
for ordinal in (2,3):
    n=0
    for x0 in XX:
        fs=Uf[ordinal,x0]
        Q=[405*x0-180,-385*x0,30*x0+155] if ordinal==2 else [39*x0,-33*(x0+1),29]
        prove_factors(Q,fs,p)
        for f in fs:
            K=make(p,f);x,u=K(x0),K.gen();y=3*(x+1)/5
            z=[K(1),x,y,u]
            L=lambda s:s**4/4-(x+1)*s**3/3+x*s*s/2
            J=lambda s:s**5/5-(x+y+1)*s**4/4+(x+y+x*y)*s**3/3-x*y*s*s/2
            k=6*(x-1)**2/(5*(x-2)*(2*x-1))
            R=[K(1),L(x)/L(K(1)),L(y)/L(K(1)),J(u)/(L(K(1))*k*u)]
            guards(z,R)
            j=ordinal-1
            three_exteriors(K,[s for i,s in enumerate(z) if i!=j],[s for i,s in enumerate(R) if i!=j],roots)
            n+=len(f)-1
    assert n==4
print("Prime 1361: both early extra-unit ordinals; 120 geometric places each with zero, one, or two genuine exterior marks.")

Fs=[[327,774,1213,1252,1056,99,694,473,596,1339,908,1350,1174,1],
    [787,1],[176,1208,1],[1236,1094,1],[862,1271,1039,1],[1149,674,474,1342,1]]
prove_factors(nz.f25(),Fs,p)
for f in Fs:
    K=make(p,f); x=K.gen()
    z,b=nz.profile(x);guards(list(z),list(b))
    three_exteriors(K,[z[0],z[2],z[3]],[b[0],b[2],b[3]],roots)
print("Prime 1361: nonzero-G delayed independent return; 750 geometric places including all exterior mark placements.")

def idet_res(A,B,da,db,p):
    """Padded Sylvester determinant, valid also on degree drops."""
    assert len(A)==da+1 and len(B)==db+1
    a=list(reversed(A));b=list(reversed(B))
    mat=[[0]*i+a+[0]*(db-1-i) for i in range(db)]
    mat += [[0]*i+b+[0]*(da-1-i) for i in range(da)]
    det=1
    for h in range(da+db):
        j=next((j for j in range(h,da+db) if mat[j][h]%p),None)
        if j is None:return 0
        if j!=h:
            mat[h],mat[j]=mat[j],mat[h];det=-det
        v=mat[h][h]%p;det=det*v%p;inv=pow(v,-1,p)
        for j in range(h+1,da+db):
            c=mat[j][h]*inv%p
            for k in range(h+1,da+db):
                mat[j][k]=(mat[j][k]-c*mat[h][k])%p
    return det%p

def iinterpolate(v,p):
    """Newton divided differences at consecutive residues."""
    a=[];prod=[1]
    for i in range(len(v)):
        m=(v[i]-ev_int(a,i,p))*pow(ev_int(prod,i,p),-1,p)%p
        a=zz(add(a,prod,m),p)
        prod=zz(mul(prod,[-i,1]),p)
    assert all(ev_int(a,i,p)==j for i,j in enumerate(v))
    return a

def ifixed(u_coeffs,t,p):
    return [ev_int(c,t,p) for c in u_coeffs]

def first_gap(p,roots,xs):
    if mode=="fast":
        Mp=fmpz_mod_poly_ctx(p)
    for x0 in xs:
        K0=make(p,[0,1]);x=K0(x0);Y=(2*x*x-x+5)/5
        V=(-306*x*x+917*x-585)/625
        L=(431*x*x-669*x+745)/575
        W=[-x+5,(-x*x+7*x-15)/2,(x*x-5*x+7)/2]
        N=[-(6992*x*x-11868*x+15640)/1150,
            -(-6133*x*x+10989*x-14295)/1150,
            -(1441*x*x-2801*x+3255)/1150]
        guards([K0(1),x,Y],[K0(1),V,L,W[-1],N[-1]])
        w=[int(j) for j in W];n=[int(j) for j in N];k=int(L);y=int(Y);v=int(V)
        assert ev_int([0,0]+w,1,p)==1 and ev_int([0,0]+w,y,p)==v
        def polys(h,s,vs):
            """Lists of polynomials in t, indexed by powers of u."""
            hx=[z*pow(x0,i,p)%p for i,z in enumerate(h)]
            hs=[z*pow(s,i,p)%p for i,z in enumerate(h)]
            E=[[(vs*q*ni-k*r*wi)%p for q,r in zip(hx,hs,strict=True)] for ni,wi in zip(n,w,strict=True)]
            B=[[0]*i+[vs*z%p]+[0]*(4-i) for i,z in enumerate(h)]
            for j,wi in enumerate(w):B[j+2]=[(q-wi*r)%p for q,r in zip(B[j+2],hs,strict=True)]
            return E,B
        for a,b in permutations(roots,2):
            f=[int(z) for z in Fpoly(K0,K0(a),K0(b))]
            assert a*y%p!=b             # both earlier exterior samples marked
            for ss,s,sv in [(1,y,v),(y,1,1)]:
                t=a*pow(ss,-1,p)%p
                E,B=polys(f,s,sv)
                ee,bb=ifixed(E,t,p),ifixed(B,t,p)
                assert ee[-1] and bb[-1]
                unit_resultant(list(map(K0,ee)),list(map(K0,bb)),2,4,K0)
                u=b*pow(t,-1,p)%p
                assert ev_int(ee,u,p)   # one earlier and the fourth marked
            Q=[z*(pow(y,i,p)-v)%p for i,z in enumerate(f)]
            assert Q[0] and Q[-1]
            E,B=polys(f,1,1)
            # If only the fourth is marked t^2 E(a/t) is a polynomial.
            marked=[]
            for j,c in enumerate(E):marked=zz(add(marked,[0]*(2-j)+c,pow(a,j,p)),p)
            if mode=="fast":
                sf=Mp(Q).factor()[1]
                assert sum(q.degree()*m for q,m in sf)==4
                for q,_ in sf:
                    K=make(p,[int(i) for i in q.coeffs()]);t=K.gen()
                    ee=[mul_at(list(map(K,r)),t,K) for r in E]
                    bb=[mul_at(list(map(K,r)),t,K) for r in B]
                    assert nzval(ee[-1]) and nzval(bb[-1])
                    unit_resultant(ee,bb,2,4,K)
                    assert nzval(mul_at(list(map(K,marked)),t,K))
            else:
                for p0 in (E[-1],B[-1],marked):
                    assert len(igcd(Q,zz(p0,p),p))==1
                # The resultant over u has t-degree <= 4*4+2*4=24.
                result=iinterpolate([idet_res(ifixed(E,t,p),ifixed(B,t,p),2,4,p) for t in range(25)],p)
                assert len(igcd(Q,result,p))==1

p=14759; roots=[1895,3410,4523,10237,11350,12865]; XX=[996,6736,7031]
prove_factors(zg.DCO,[[(-a)%p,1] for a in roots],p)
prove_factors(zg.H3,[[(-x)%p,1] for x in XX],p)
first_gap(p,roots,XX)
print("Prime 14759: 90 geometric early independent pure places; all zero-, one-, and two-mark placements excluded.")
