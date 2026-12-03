#!/usr/bin/env python3
"""Exact charged-zero insertion after the fourth weighted nonzero debut."""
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

R=[0,1]; H=[1,-4,1]; v=[0,-1,-1]; M=[5,-14,5]
a=mul(pp(R,3),[2,-1]);b=[-1,2]
c=mul(mul(mul(pp(R,3),[-2,1]),[1,2,1]),mul(M,H))
CC=[]
for j in range(6):
    P,e=div(add(a,scale(mul(b,pp(R,j)),-1)),[-1,1]);assert not e
    Q,e=div(add(c,scale(mul(pp(H,5-j),pp(v,j)),-1)),[-1,1]);assert not e
    CC.append((P,Q))
def evZ(f,x):return sum(v*x**j for j,v in enumerate(f))
for i,(P,Q) in enumerate(CC):
    assert val(P,R)>=min(i,3) and val(Q,R)>=min(i,3)
    assert len(P)-1<=[3,3,3,3,4,5][i] and len(Q)-1<=9
    assert not evZ(add(Q,scale(P,81)),2) # exact r=2 row operation.
    assert sum(q*2**(len(Q)-1-j) for j,q in enumerate(Q))==0 # exact value at 1/2.
    assert val(add(Q,scale(P,16)),[-1,1])>=1
assert val(CC[0][0],[-1,1])>=2
assert val(add(CC[0][1],scale(CC[0][0],16)),[-1,1])>=3
rv=gram_bound([0,1,2,3,3,3],[0,1,2,3,3,3]);rd=gram_bound([3,3,3,3,4,5],[9]*6,True)
assert (rv,rd)==(15,70)
print("Exact Z[r] valuation factors (0,1,2,1/2): (15,7,5,5); degree maximum 70.")

def ff(C,f,Z):
    return [sum(f[i]*comb(i,j) for i in range(j,6))*pow(-Z,j,C.p)%C.p for j in range(6)]

def det(C,x,y):
    p=C.p;d=len(x)-1;e=len(y)-1
    X=[x[::-1],y[::-1]]
    R=[[0]*i+X[0]+[0]*(e-i-1) for i in range(e)]
    R.extend([0]*i+X[1]+[0]*(d-i-1) for i in range(d))
    prod=1
    for j in range(e+d):
        k=next((k for k in range(j,e+d) if R[k][j]%p),None)
        if k is None:return 0
        if k!=j:R[j],R[k]=R[k],R[j];prod=-prod
        pivot=R[j][j]%p
        prod=prod*pivot%p
        inv=C.inv(pivot)
        for h in range(j+1,e+d):
            z=R[h][j]*inv%p
            if z:
                for i in range(j+1,e+d):R[h][i]=(R[h][i]-z*R[j][i])%p
    return prod

def row_coeffs(C,f,Z):
    return tuple([C.scale(ab[k],b) for ab,b in zip(CC,ff(C,f,Z))] for k in range(2))

def literal(C,F,G):
    rs=[];N=[1]
    for r in range(71):
        a=[C.ev(u,r) for u in F];b=[C.ev(u,r) for u in G]
        assert len(a)==len(b)==6  # fixed padded dimension, even at scalar lead zero.
        val=det(C,a,b)
        rr=(val-C.ev(rs,r))*C.inv(C.ev(N,r))%C.p
        rs=C.add(rs,C.scale(N,rr))
        N=C.mul(N,[-r,1])
    return rs

def fast(C,F,G):
    c=nmod_mpoly_ctx.get(('A','r'),C.p);A,r=c.gens()
    a,b=(sum(int(u)*A**i*r**j for i,line in enumerate(dd) for j,u in enumerate(line)) for dd in (F,G))
    assert a.degrees()==(5,5) and b.degrees()==(5,9)
    d=a.resultant(b,'A');assert d.degrees()==(0,70)
    z=d.to_dict()
    return [int(z.get((0,i),0)) for i in range(71)]

def remove(C,L):
    assert len(L)==71 and L[-1] and not any(L[:15])
    L=L[15:]
    for root,n in ((1,7),(2,5),(C.inv(2),5)):
        for _ in range(n):
            q=[];a=0
            for t in reversed(L):
                q.append(a);a=(t+root*a)%C.p
            assert not a
            L=list(reversed(q[1:]))
    assert len(L)==39 and L[-1]
    return L

class VecP:
    def __init__(self,E,v):
        self.E=E
        self.v=self.trim(v if isinstance(v,list) else [E(v) if isinstance(v,int) else v])
    @staticmethod
    def trim(v):
        v=list(v)
        while v and not v[-1].v:v.pop()
        return v
    def to(self,o):return o if isinstance(o,VecP) else VecP(self.E,o)
    def __add__(self,o):
        o=self.to(o);E=self.E
        return self.to([(self.v[i] if i<len(self.v) else E(0))+(o.v[i] if i<len(o.v) else E(0))
                        for i in range(max(len(self.v),len(o.v)))])
    __radd__=__add__
    def __neg__(self):return self.to([-u for u in self.v])
    def __sub__(self,o):return self+-self.to(o)
    def __rsub__(self,o):return self.to(o)+-self
    def __mul__(self,o):
        o=self.to(o);E=self.E
        if not self.v or not o.v:return self.to([])
        c=[E(0)]*(len(self.v)+len(o.v)-1)
        for i,a in enumerate(self.v):
            for j,b in enumerate(o.v):c[i+j]=c[i+j]+a*b
        return self.to(c)
    __rmul__=__mul__
    def __pow__(self,n):
        r=self.to(1)
        for _ in range(n):r=r*self
        return r
    def __truediv__(self,n):
        assert isinstance(n,int)
        return self*self.to(1/self.E(n))
    def __call__(self,u):
        p=self.E(0)
        for v in reversed(self.v):p=p*u+v
        return p
    def coeffs(self):return self.v
    def degree(self):return len(self.v)-1
    def is_zero(self):return not self.v
    def exact(self,d):
        b=d.v;r=list(self.v);E=self.E
        l=1/b[-1];q=[E(0)]*max(len(r)-len(b)+1,0)
        while len(r)>=len(b):
            k=len(r)-len(b);s=r[-1]*l;q[k]=s
            for i,v in enumerate(b):r[k+i]=r[k+i]-s*v
            r=self.trim(r)
        return self.to(q),self.to(r)
    def gcd(self,d):
        a,b=self,d
        while not b.is_zero():a,b=b,a.exact(b)[1]
        return a

def pure4(C,f,t,r,A,E,Poly):
    zero=E(0);one=E(1);Z=(1-t)%C.p
    h=r*r-4*r+1;s=-r*(r+1)/h
    dr=(2*r-1)*(2-r);M=5*r*r-14*r+5
    _=1/(r*(r-1)*(r+1)*A*dr*h*M)
    ff=lambda w:sum(int(b)*w**i for i,b in enumerate(f))
    F=ff(1-Z*A);_ =1/F
    x=Poly([zero,one]);B=lambda u:Poly([u])
    Q3=(x-1)*(x-B(r))*(x-B(s));P4=x*Q3
    J=lambda poly,k=0:Poly([zero]*(k+1)+[u*C.inv(i+k+1) for i,u in enumerate(poly.coeffs())])
    ip4=J(P4);ixp4=J(P4,1)
    phi0=lambda y:y**4/4-(1+r)*y**3/3+r*y*y/2
    phi=x**4/4-x**3*B((1+r)/3)+x*x*B(r/2)
    Fw=ff(1-Z*x*B(A))
    delta=B(phi0(one))*Fw-B(F)*phi
    if direct:
        b,rem=delta.exact(Q3)
    else:
        b,rem=divmod(delta,Q3)
    assert rem.is_zero()
    ell=(B(r*(1+r))-x*B(6*(1-r)**2))*B(1/(5*dr))
    ka=B(-h/(10*dr))
    E4=(ell-B(s))*b*b+((1-ka)*x-ell)*x*B(F)*b+ka*x**3*B(F*F)
    data=(one,r,s); I=Poly([])
    if direct:
        # Interpolate its coefficient linear in the prospective fourth separately.
        for u in data:
            L=B(one)
            for v in data:
                if u.v!=v.v:L=L*(x-B(v))*B(1/(u-v))
            a=ixp4(u)/(u*phi0(u));b=ip4(u)/(u*phi0(u))
            I=I+L*(B(a)-x*B(b))
    else:
        for u in data:
            L=B(one)
            for v in data:
                if u!=v:L=L*(x-B(v))*B(1/(u-v))
            I=I+L*(B(ixp4(u))-x*B(ip4(u)))*B(1/(u*phi0(u)))
    W=B(F)*(ixp4-x*ip4)-x*B(phi0(one))*Fw*I
    if direct:
        G,rem=W.exact(P4)
        assert rem.is_zero()
        assert (E4.degree(),G.degree())==(5,5)
        # Extended Euclidean divisions over the whole quotient require units
        # and check all 5/5 fibres without selecting a factor.
        assert E4.gcd(G).degree()==0
    else:
        G,rem=divmod(W,P4);assert rem.is_zero()
        assert (E4.degree(),G.degree())==(5,5)
        assert E4.gcd(G).degree()==0

for p in (5581,202751):
    C=Fixed(p,direct); total=0; dig=sha256();lead=1
    pm=fmpz_mod_poly_ctx(p) if not direct else None
    for t in C.roots:
        Z=(1-t)%p
        f=C.hull(tuple(u for u in C.roots if u!=t))
        assert len(f)==6 and f[-1]==1 and Z
        F,G=row_coeffs(C,f,Z)
        R0=literal(C,F,G) if direct else fast(C,F,G)
        L=remove(C,R0)
        lead=lead*L[-1]%p
        g=C.scale(L,C.inv(L[-1]))
        for e in g:dig.update(int(e).to_bytes(4,"big"))
        if direct:
            X=QMod(C,g)
            assert X.inv(F[-1]) and X.inv(G[-1])
            A0=[X.fold(u) for u in F];B0=[X.fold(u) for u in G]
            q=X.qgcd(A0,B0)
            assert len(q)==2 and q[1]==[1]
            A=X.fold(C.scale(q[0],-1))
            assert not X.at(A0,A) and not X.at(B0,A)
            E=lambda u:Qe(X,u)
            pure4(C,f,t,E([0,1]),E(A),E,lambda v:VecP(E,v))
            total+=38
        else:
            Rpoly=nmod_poly(g,p); prod=nmod_poly([1],p)
            for gg,j in Rpoly.factor()[1]:
                d=gg.degree();mod=pm([int(k) for k in gg])
                E=fq_default_ctx(modulus=mod,fq_type='FQ_NMOD',var='r')
                r=E.gen();A_ring=fq_default_poly_ctx(E)
                ev=lambda ff:sum(int(u)*r**k for k,u in enumerate(ff))
                a,b=(A_ring([ev(v) for v in zz]) for zz in (F,G))
                assert (a.degree(),b.degree())==(5,5)
                div=a.gcd(b);assert div.degree()==1
                A=-div[0]/div[1]
                pure4(C,f,t,r,A,E,A_ring)
                prod*=gg**j;total+=j*d
            assert prod==Rpoly
    assert total==228 and lead
    print(f"{p}: all 6 fixed fibres, all {total} regular ratio residue degrees pass degree-5/5 pure and E4 gcd; lead {lead}; coefficients {dig.hexdigest()}.")
