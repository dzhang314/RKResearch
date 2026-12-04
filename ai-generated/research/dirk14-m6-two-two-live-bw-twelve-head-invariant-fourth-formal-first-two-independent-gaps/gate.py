#!/usr/bin/env python3
"""Fixed formal-scale certificates in the four independent-pair branches."""
import importlib.util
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
pf=load("pf","raw16-pure-fifth-exclusion","pure_form.py")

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

def easy(data,K):
    x,y,u,bs=data
    assert all(map(nzval,(x,y,u,x-1,y-1,u-1,x-y,x-u,u-y,*bs)))
    Q=[]
    for s,b in zip((K(1),y,u),bs,strict=True):
        v=s/x
        if mode=="fast":
            acc=[K(zg.DCO[n])*sum((v**j for j in range(n)),K(0))/b for n in range(1,7)]
        else:
            acc=[];w=K(0)
            for n in range(1,7):
                w=1+v*w
                acc.append(zg.DCO[n]*w/b)
        Q.append(acc)
    P=[(y-1)*z-(u-1)*m+(u-y)*n for n,m,z in zip(*Q,strict=True)]
    unit_resultant(P,list(map(K,zg.DCO)),5,6,K)

p=131
prove_factors(zg.DCO,[[(-a)%p,1] for a in zg.AR],p)
prove_factors(zg.H3,[[(-x)%p,1] for x,fs in zg.RAW14],p)
L14=L13=0
for x,fs in zg.RAW14:
    prove_factors(zg.quadratic(x),fs,p)
    for f in fs:
        K=make(p,f);easy(zg.nodes14(K,x,K.gen()),K);L14+=6*(len(f)-1)
prove_factors(zg.RCO,zg.RAW13,p)
for f in zg.RAW13:
    K=make(p,f);easy(zg.nodes13(K,K.gen()),K);L13+=6*(len(f)-1)
assert (L14,L13)==(36,72)
p=101
prove_factors(nz.f25(),nz.FACTORS,p);L=0
for f in nz.FACTORS:
    K=make(p,f)
    (_,x,y,u),(b1,bx,by,bu)=nz.profile(K.gen())
    assert nzval(bx)
    easy((x,y,u,(b1,by,bu)),K)
    L+=6*(len(f)-1)
assert L==150
print("Marked carrier scale: 36 early G-zero, 72 delayed G-zero and 150 delayed nonzero-G places excluded.")

p=14759
X=[996,6736,7031];Ar=[1895,3410,4523,10237,11350,12865]
prove_factors(pf.D,[[(-a)%p,1] for a in Ar],p)
prove_factors(zg.H3,[[(-x)%p,1] for x in X],p)
K0=make(p,[0,1]);L=0
for x0 in X:
    for a0 in Ar:
        x,a=K0(x0),K0(a0);t=a/x
        dat=pf.constant_data(x,K0,nzval)
        y,V,F0,W2,N2,*_=dat
        assert all(map(nzval,(a,t,y-1)))
        F=pf.divlin(list(map(K0,pf.D)),a)
        H1,Hy=pf.at(F,t),pf.at(F,t*y)/V
        m=(Hy-H1)/(y-1)
        if mode=="fast":
            Q=pf.sub([c*t**j for j,c in enumerate(F)],pf.mul([0,0]+W2,[H1-m,m]))
        else:
            Q=[K0(c)*t**j for j,c in enumerate(F)]
            for j,c in enumerate(W2):
                Q[2+j]=Q[2+j]-(H1-m)*c
                Q[3+j]=Q[3+j]-m*c
        Q,r=divfield(Q,[y,-1-y,K0(1)],K0)
        assert len(Q)==4 and not r
        A=[int(c) for c in Q]
        facts=factor_base(A,p)
        assert all(e==1 for f,e in facts)
        fs=[f for f,e in facts]
        prove_factors(A,fs,p)
        for f in fs:
            K=make(p,f); x,a,u=K(x0),K(a0),K.gen();t=a/x
            dat=pf.constant_data(x,K,nzval)
            y,V,_,W2,N2,p4,J4,E,k,C=dat
            assert all(map(nzval,(u,u-1,u-x,u-y,pf.at(W2,u),pf.at(N2,u),E)))
            VU,chi,J5,cubic=pf.fifth(x,u,dat,K,nzval)
            # Verify the marked fourth equation itself and test the real fifth scalar law.
            Ft=[c*t**j for j,c in enumerate(pf.divlin(list(map(K,pf.D)),a))]
            H1,Hy=pf.at(Ft,1),pf.at(Ft,y)/V
            assert (y-1)*pf.at(Ft,u)==VU*(H1*(y-u)+Hy*(u-1))
            test=pf.sub(pf.mul(J5,[y*H1-Hy,Hy-H1]),pf.scale(pf.mul(chi,Ft),E*(y-1)))
            unit_resultant(cubic,test,3,7,K)
            L+=len(f)-1
assert L==54
print("Marked early nonzero-G scale: all 54 fourth places exclude the undivided fifth read.")
