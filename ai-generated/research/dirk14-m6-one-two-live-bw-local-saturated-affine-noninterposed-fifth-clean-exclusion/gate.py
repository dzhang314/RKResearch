#!/usr/bin/env python3
"""Exact actual fourth contact in the noninterposed affine fifth-clean case."""
from itertools import combinations
from pathlib import Path
from os import environ,pathsep
from hashlib import sha256
from sys import argv,path
key="dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-four-earlier-exclusion"
here=Path(__file__).resolve().parent
digest=next(k.split("\t")[1] for k in (here/"PINNED.tsv").read_text().splitlines() if k.split("\t")[0]==key)
root=next(Path(p).resolve()/key for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
          if (Path(p)/key/"SHA256SUMS").is_file()
          and sha256((Path(p)/key/"SHA256SUMS").read_bytes()).hexdigest()==digest)
path.insert(0,str(root))
from fixed import Fixed, PRIMES, D
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
from math import comb
from collections import Counter
if not direct:
    from flint import nmod_mpoly_ctx, nmod_poly, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

# Exact Z[r] coefficient construction and integer determinant bounds.
def trim(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return a
def add(a,b):
    return trim((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
def scale(a,c):return trim(x*c for x in a)
def mul(a,b):
    if not a or not b:return []
    t=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):t[i+j]+=x*y
    return trim(t)
def pp(a,n):
    r=[1]
    for _ in range(n):r=mul(r,a)
    return r
def div(a,b):
    t=list(a);q=[0]*max(0,len(t)-len(b)+1)
    while len(t)>=len(b):
        k=len(t)-len(b);x,e=divmod(t[-1],b[-1])
        assert not e
        q[k]=x;t=add(t,[0]*k+scale(b,-x))
    return trim(q),t
def val(a,b):
    n=0
    while a:
        q,e=div(a,b)
        if e:return n
        a=q;n+=1
    raise AssertionError("zero coefficient")
def gram_bound(u,v,maximum=False):
    n,m=len(u)-1,len(v)-1
    lines=[[None]*i+u[::-1]+[None]*(m-i-1) for i in range(m)]
    lines += [[None]*i+v[::-1]+[None]*(n-i-1) for i in range(n)]
    state={0:0}
    pick=max if maximum else min
    for row in lines:
        nxt={}
        for used,score in state.items():
            for j,w in enumerate(row):
                if w is None or (used>>j)&1:continue
                key=used|(1<<j)
                nxt[key]=pick(nxt.get(key,score+w),score+w)
        state=nxt
    return state[(1<<(m+n))-1]
R=[0,1];H=[1,-4,1];v=[0,-1,-1];M=[5,-14,5]
divisor=mul(pp([-1,1],2),mul([-2,1],[-1,2]))
cc=[]
for j in range(6):
    raw=add(mul(pp(H,5-j),pp(v,j)),
            scale(mul(mul([1,2,1],M),
                      add(mul(pp(R,4),pp([-2,1],2)),
                          mul(pp([-1,2],2),pp(R,j)))),-1))
    q,e=div(raw,divisor)
    assert not e;cc.append(q)
v0=[val(t,R) for t in cc];v1=[val(t,[1,1]) for t in cc];m0=[len(t)-1 for t in cc]
assert v0==[0,1,2,3,4,4] and v1==[0,1,2,3,2,3] and m0==[6,6,6,6,6,7]
a=gram_bound(v0,[0,0,0,2,2,4,4]);b=gram_bound(v1,[0,1,0,1,0,1,2]);m=gram_bound(m0,[4,5,6,5,6,5,6],True)
assert (a,b,m)==(16,6,70)
print("Exact Z[r] contents and degree bound:",a,b,m)

def scalar_det(C,a,b):
    p=C.p
    rows=[[0]*i+a[::-1]+[0]*(5-i) for i in range(6)]
    rows.extend([0]*i+b[::-1]+[0]*(4-i) for i in range(5))
    out=1
    for j in range(11):
        k=next((k for k in range(j,11) if rows[k][j]%p),None)
        if k is None:return 0
        if k!=j:rows[j],rows[k]=rows[k],rows[j];out=-out
        t=rows[j][j]%p
        u=C.inv(t);out=out*t%p
        for k in range(j+1,11):
            q=rows[k][j]*u%p
            if q:
                for h in range(j+1,11):
                    rows[k][h]=(rows[k][h]-q*rows[j][h])%p
    return out

def beta(C,f,Z):
    return [sum(f[i]*comb(i,j) for i in range(j,6))*pow(-Z,j,C.p)%C.p for j in range(6)]
def pieces():
    r=[0,1];h=[1,-4,1];v=[0,-1,-1]
    w0=add(mul([1,1],h),v);w1=add(mul(r,h),mul([1,1],v));w2=mul(r,v)
    return [[scale(h,420//(i+4)),scale(w0,-(420//(i+3))),scale(w1,420//(i+2)),
             scale(w2,-(420//(i+1)))] for i in (1,2,3)]
js=pieces()
delc=[[] for _ in range(7)]
for i in range(4):
    for j in range(4):
        delc[i+j]=add(delc[i+j],add(mul(js[0][i],js[2][j]),scale(mul(js[1][i],js[1][j]),-1)))

def literal(C,f,Z):
    P=[C.scale(q,b) for q,b in zip(cc,beta(C,f,Z))]
    result=[];N=[1]
    for r in range(m+1):
        cd=scalar_det(C,[C.ev(q,r) for q in P],[C.ev(q,r) for q in delc])
        z=(cd-C.ev(result,r))*C.inv(C.ev(N,r))%C.p
        result=C.add(result,C.scale(N,z))
        N=C.mul(N,[-r,1])
    return result
def fast(C,f,Z):
    c=nmod_mpoly_ctx.get(('A','r'),C.p)
    A,r=c.gens();H=r*r-4*r+1;v=-r*(r+1);M=5*r*r-14*r+5
    def fy(y,h):
        return sum(int(b)*y**j*h**(5-j) for j,b in enumerate(f))
    F=fy(1-Z*A,1);Fr=fy(1-Z*A*r,1);Fv=fy(H-Z*A*v,H)
    q=Fv-(r+1)**2*M*(r**4*(r-2)**2*F+(2*r-1)**2*Fr)
    P,e=divmod(q,(r-1)**2*(r-2)*(2*r-1));assert e.is_zero()
    J=lambda i:H*(420//(i+4))-A*((1+r)*H+v)*(420//(i+3))+A**2*(r*H+(1+r)*v)*(420//(i+2))-A**3*r*v*(420//(i+1))
    Del=J(1)*J(3)-J(2)**2
    assert P.degrees()==(5,7) and Del.degrees()==(6,6)
    assert P==sum(u*A**i*r**j for i,b in enumerate(beta(C,f,Z)) for j,u in enumerate(C.scale(cc[i],b)))
    assert Del==sum(u*A**i*r**j for i,b in enumerate(delc) for j,u in enumerate(C.norm(b)))
    d=P.resultant(Del,'A')
    assert d.degrees()==(0,m)
    z=d.to_dict()
    return [int(z.get((0,i),0)) for i in range(m+1)]

class QMod:
    """Independent F_p[r]/g with extended Euclidean unit gates."""
    def __init__(self,C,g):self.C=C;self.g=g
    def mul(self,a,b):return self.C.rem(self.C.mul(a,b),self.g)
    def inv(self,a):
        C=self.C
        u,v=self.g,a
        x,y=[],[1]
        while v:
            r=list(u);q=[]
            while len(r)>=len(v):
                d=len(r)-len(v);c=r[-1]*C.inv(v[-1])%C.p
                q=C.add(q,[0]*d+[c]);r=C.sub(r,[0]*d+C.scale(v,c))
            u,v=v,r
            x,y=y,C.rem(C.sub(x,C.mul(q,y)),self.g)
        assert len(u)==1,("nonunit",a,self.g)
        inv=C.scale(x,C.inv(u[0]))
        assert self.mul(a,inv)==[1]
        return inv
    def at(self,s,w):
        v=[]
        for u in reversed(s):v=self.C.add(self.mul(v,w),u)
        return v
    def fold(self,p):return self.C.rem(p,self.g)
    def qgcd(self,a,b):
        C=self.C
        while b:
            r=list(a);i=self.inv(b[-1])
            while len(r)>=len(b):
                d=len(r)-len(b);t=self.mul(r[-1],i)
                for j,e in enumerate(b):r[d+j]=C.sub(r[d+j],self.mul(t,e))
                r=trim(r)
            a,b=b,r
        return [self.mul(t,self.inv(a[-1])) for t in a]

class Qe:
    def __init__(self,ctx,v):
        self.ctx=ctx;self.v=ctx.fold([v] if isinstance(v,int) else v)
    def to(self,o):return o if isinstance(o,Qe) else Qe(self.ctx,o)
    def __add__(self,o):return Qe(self.ctx,self.ctx.C.add(self.v,self.to(o).v))
    __radd__=__add__
    def __neg__(self):return Qe(self.ctx,self.ctx.C.scale(self.v,-1))
    def __sub__(self,o):return self+-self.to(o)
    def __rsub__(self,o):return self.to(o)+-self
    def __mul__(self,o):return Qe(self.ctx,self.ctx.mul(self.v,self.to(o).v))
    __rmul__=__mul__
    def __truediv__(self,o):return Qe(self.ctx,self.ctx.mul(self.v,self.ctx.inv(self.to(o).v)))
    def __rtruediv__(self,o):return self.to(o)/self
    def __pow__(self,n):
        v=self.to(1)
        for _ in range(n):v=v*self
        return v

def chart(C,f,Z,r,A,J1,J2,field):
    # Each arithmetic branch tests every factor's true denominator.
    # Return a unit determinant value; direct uses the original quartic form.
    H=r*r-4*r+1; s=-r*(r+1)/H
    D=(2*r-1)*(2-r)
    M=5*r*r-14*r+5
    guard=r*(r-1)*(r+1)*H*D*M*J1*A
    _=1/guard
    w=J2/(J1*A)
    p4=w*(w-1)*(w-r)*(w-s)
    _=1/p4
    def phi(y):return y**4/4-(1+r)*y**3/3+r*y*y/2
    def ev(y):
        x=field(0)
        for b in reversed(f):x=x*y+int(b)
        return x
    F=ev(1-Z*A);Fr=ev(1-Z*A*r);Fw=ev(1-Z*A*w)
    _=1/(F*Fr*Fw)
    phi0=phi(field(1));phi1=phi(r);phi2=phi(s)
    _=1/phi2
    ellf=((r-w)*F/phi0+(w-1)*Fr/phi1)/(r-1)
    rio=Fw/ellf
    ell=(r*(1+r)-6*(1-r)**2*w)/(5*D)
    ka=-H/(10*D)
    if direct:
        Iphi=w**5/20-(1+r)*w**4/12+r*w**3/6
        Ixp=w**5/5-(1+r)*w**4/4+r*w**3/3
        Ip4=Ixp-s*phi(w)
        val=p4*(Iphi-rio*(w-ell))+(rio-phi(w))*(Ip4-rio*(ell-s))
        val= -val/p4**2
    else:
        kk=(rio-phi(w))/p4
        val=(ell-s)*kk**2+((1-ka)*w-ell)*kk+ka*w
    _=1/val
    return val

for p in (2591,202751):
    C=Fixed(p,direct); total=0; dig=sha256();lead=1
    pm=fmpz_mod_poly_ctx(p) if not direct else None
    for t in C.roots:
        Z=(1-t)%p
        f=C.hull(tuple(u for u in C.roots if u!=t))
        assert len(f)==6 and f[-1]==1 and Z
        R0=literal(C,f,Z) if direct else fast(C,f,Z)
        assert len(R0)==71 and not any(R0[:16]) and R0[-1]
        L=R0[16:]
        for i in range(6):
            q=C.rem(L,[1,1]); assert not q
            # Synthetic division, with exact remainder checked above.
            inv=0; P=[]
            for c in reversed(L):
                P.append(inv); inv=(c-inv)%p
            assert not inv
            L=list(reversed(P[1:]))
        lead=lead*L[-1]%p
        g=C.scale(L,C.inv(L[-1]))
        assert len(g)==49
        for e in g:dig.update(int(e).to_bytes(4,"big"))
        coef=[C.scale(d,b) for d,b in zip(cc,beta(C,f,Z))]
        if direct:
            X=QMod(C,g)
            assert X.inv(coef[-1]) and X.inv(delc[-1])
            A0=[X.fold(u) for u in coef]; B0=[X.fold(u) for u in delc]
            q=X.qgcd(A0,B0)
            assert len(q)==2 and q[1]==[1],(p,t,len(q))
            A=X.fold(C.scale(q[0],-1))
            assert not X.at(A0,A) and not X.at(B0,A)
            J1,J2=(X.at([X.fold(u) for u in js[i]],A) for i in (0,1))
            E=lambda u:Qe(X,u)
            chart(C,f,Z,E([0,1]),E(A),E(J1),E(J2),E)
            total+=48
        else:
            Rpoly=nmod_poly(g,p); prod=nmod_poly([1],p)
            for gg,j in Rpoly.factor()[1]:
                d=gg.degree()
                mod=pm([int(k) for k in gg])
                E=fq_default_ctx(modulus=mod,fq_type='FQ_NMOD',var='r')
                r=E.gen(); A_ring=fq_default_poly_ctx(E)
                ev=lambda ff:sum(int(u)*r**k for k,u in enumerate(ff))
                a,b=(A_ring([ev(v) for v in zz]) for zz in (coef,delc))
                assert (a.degree(),b.degree())==(5,6),(p,t,gg)
                div=a.gcd(b);assert div.degree()==1,(p,t,gg,div)
                A=-div[0]/div[1];assert a(A).is_zero() and b(A).is_zero()
                J1,J2=(A_ring([ev(v) for v in js[i]])(A) for i in (0,1))
                chart(C,f,Z,r,A,J1,J2,E)
                prod*=gg**j;total+=j*d
            assert prod==Rpoly
    assert total==288 and lead
    print(f"{p}: 6 fixed fibres, all {total} residue degrees pass linear scale and genuine fourth; lead {lead}; coefficients {dig.hexdigest()}.")
