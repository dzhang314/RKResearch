#!/usr/bin/env python3
"""Exact separate repeated and new seventh-clean finite contacts."""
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

from itertools import permutations
branch=(here/'branch.txt').read_text().strip()
assert branch in ('repeat','new')
def iszero(x):return not x.v if direct else x.is_zero()
def small_det(M):
    n=len(M)
    E=M[0][0].to(0) if direct else M[0][0]*0
    out=E
    if n==5 and not direct:
        A=[list(row) for row in M]
        out=E+1
        for i in range(n):
            j=next((j for j in range(i,n) if not iszero(A[j][i])),None)
            if j is None:return E
            if i!=j:A[i],A[j]=A[j],A[i];out=-out
            d=A[i][i];out*=d
            for j in range(i+1,n):
                q=A[j][i]/d
                for k in range(i+1,n):A[j][k]-=q*A[i][k]
        return out
    for t in permutations(range(n)):
        v=E+(-1)**sum(t[i]>t[j] for i in range(n) for j in range(i+1,n))
        for i in range(n):v*=M[i][t[i]]
        out+=v
    return out

class RootRing:
    def __init__(self,C,coeff):self.C=C;self.coeff=coeff;self.n=len(coeff)-1;assert coeff[-1].v==[1]
    def red(self,co):
        c=list(co);n=self.n
        while len(c)>n:
            b=c.pop();k=len(c)-n
            for j in range(n):c[k+j]=c[k+j]-b*self.coeff[j]
        return c+[self.C(0)]*(n-len(c))
    def unit(self,v):
        n=self.n
        cs=[self.red([self.C(0)]*i+v.v) for i in range(n)]
        d=small_det([[cs[j][i] for j in range(n)] for i in range(n)])
        _=1/d

class Root:
    def __init__(self,ctx,v):
        self.ctx=ctx
        self.v=ctx.red(v if isinstance(v,list) else [ctx.C(v) if isinstance(v,int) else v])
    def to(self,o):return o if isinstance(o,Root) else Root(self.ctx,o)
    def __add__(self,o):return Root(self.ctx,[a+b for a,b in zip(self.v,self.to(o).v)])
    __radd__=__add__
    def __neg__(self):return Root(self.ctx,[-a for a in self.v])
    def __sub__(self,o):return self+-self.to(o)
    def __rsub__(self,o):return self.to(o)+-self
    def __mul__(self,o):
        c=[self.ctx.C(0)]*(2*self.ctx.n-1)
        for i,a in enumerate(self.v):
            for j,b in enumerate(self.to(o).v):c[i+j]=c[i+j]+a*b
        return Root(self.ctx,c)
    __rmul__=__mul__
    def __pow__(self,n):
        z=self.to(1)
        for _ in range(n):z=z*self
        return z
    def __truediv__(self,n):
        assert isinstance(n,int)
        return self*self.to(1/self.ctx.C(n))

def addp(E,a,b):
    c=[E(0)]*max(len(a),len(b))
    for i,u in enumerate(a):c[i]=c[i]+u
    for i,u in enumerate(b):c[i]=c[i]+u
    return c
def mulp(E,a,b):
    c=[E(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]=c[i+j]+u*v
    return c
def evalp(E,a,x):
    u=E(0)
    for v in reversed(a):u=u*x+v
    return u

def solve(E,a,b):
    n=len(a)
    if not direct:
        m=[list(row)+[bb] for row,bb in zip(a,b)]
        for i in range(n):
            k=next((j for j in range(i,n) if not iszero(m[j][i])),None)
            assert k is not None, "singular finite fixed-node fit"
            m[k],m[i]=m[i],m[k]
            h=m[i][i]
            m[i]=[q/h for q in m[i]]
            for j in range(n):
                if j!=i:
                    q=m[j][i];m[j]=[u-q*v for u,v in zip(m[j],m[i])]
        return [row[-1] for row in m]
    d=small_det(a)
    return [small_det([[b[i] if j==k else a[i][j] for j in range(n)] for i in range(n)])/d
            for k in range(n)]

def fit(E,C,f,t,r,A):
    Z=(1-t)%C.p
    h=r*r-4*r+1;s=-r*(r+1)/h
    Dr=(2*r-1)*(2-r);M=5*r*r-14*r+5
    _=1/(r*(r-1)*(r+1)*h*Dr*M*A)
    Q3=[E(1)]
    for v in (A,r*A,s*A):Q3=mulp(E,Q3,[-v,E(1)])
    lt=C.inv(t*C.ev(f,t))
    Pt=C.scale([0]+f,lt)
    if branch=='repeat':
        c7=-15*C.inv(56)*C.inv(154594440)*lt*C.inv(C.beta[t]*pow(Z,8,C.p))%C.p
        c8=(4-28*t*C.inv(27))*C.inv(Z)*c7%C.p
        assert c7 and c8
        Q4=mulp(E,Q3,[E(-1),E(1)])
        j=lambda k:sum(u*C.inv(i+k+1) for i,u in enumerate(Q4))
        J1,J2,J3,J4=(j(n) for n in (1,2,3,4))
        L=J3+c7;N=J4+c8-(1+A*(1+r+s))*c7
        if direct:
            e,p=solve(E,[[-J2,J1],[-L,J2]],[-L,-N])
        else:
            d=J1*L-J2*J2
            e=(J1*N-J2*L)/d;p=(J2*N-L*L)/d
        assert iszero(J3-e*J2+p*J1+c7) and iszero(N-e*L+p*J2)
        return [p,-e,E(1)]
    Df=[i*f[i] for i in range(1,6)]
    eq=[];rhs=[]
    for q in C.roots:
        if q==t:continue
        y=E((1-q)*C.inv(Z)%C.p)
        fixed=-C.beta[q]*C.ip_at(Pt,q)*C.ev(Df,q)%C.p
        assert fixed
        v=fixed*evalp(E,Q3,y)
        eq.append([-v*y*y,v*y,-v,-E(1),-y]);rhs.append(-v*y*y*y)
    values=solve(E,eq,rhs)
    assert all(iszero(sum(x*y for x,y in zip(a,values))-b) for a,b in zip(eq,rhs))
    e1,e2,e3,_,_=values
    return [-e3,e2,-e1,E(1)]

def chart(E,C,f,t,r,A,q):
    h=r*r-4*r+1;s=-r*(r+1)/h;Z=(1-t)%C.p
    D=(2*r-1)*(2-r)
    phi=lambda x:x**4/4-(1+r)*x**3/3+r*x*x/2
    ph0=phi(E(1));_ =1/(ph0*phi(r)*phi(s))
    F=evalp(E,[E(int(u)) for u in f],1-Z*A);_ =1/F
    if direct:
        R=RootRing(E,q);B=lambda u:Root(R,u)
        x=B([E(0),E(1)])
    else:
        A_ring=fq_default_poly_ctx(E);B=lambda u:A_ring([u])
        Q=A_ring(q);x=A_ring.gen()
    br=B(r);bs=B(s)
    w=x*B(1/A);p4=w*(w-1)*(w-br)*(w-bs)
    psi=w**4/4-(w**3*B(1+r))/3+w*w*B(r)/2
    val=B(E(0));cw=1-x*B(E(Z))
    for z in reversed(f):val=val*cw+int(z)
    delta=val*B(ph0)-psi*B(F)
    ell=(B(r*(1+r))-w*B(6*(1-r)**2))*B(1/(5*D))
    k=B(-h/(10*D))
    if direct:
        # Original literal E4 multiplied by F^2 (not its compressed derivative).
        rho=val*B(ph0/F)
        Iphi=w**5/20-(w**4*B(1+r))/12+w**3*B(r)/6
        Ixp=w**5/5-(w**4*B(1+r))/4+w**3*B(r)/3
        I4=Ixp-psi*bs
        E4=p4*(Iphi-rho*(w-ell))+(rho-psi)*(I4-rho*(ell-bs))
        R.unit(p4);R.unit(val);R.unit(E4)
    else:
        E4=(ell-bs)*delta*delta+((1-k)*w-ell)*p4*delta*B(F)+k*w*p4*p4*B(F*F)
        assert p4.gcd(Q).degree()==0 and val.gcd(Q).degree()==0 and E4.gcd(Q).degree()==0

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
        gg=C.scale(L,C.inv(L[-1]))
        assert len(gg)==39
        for e in gg:dig.update(int(e).to_bytes(4,"big"))
        if direct:
            X=QMod(C,gg)
            assert X.inv(F[-1]) and X.inv(G[-1])
            A0=[X.fold(u) for u in F];B0=[X.fold(u) for u in G]
            q=X.qgcd(A0,B0)
            assert len(q)==2 and q[1]==[1],(p,t,len(q))
            A=X.fold(C.scale(q[0],-1))
            assert not X.at(A0,A) and not X.at(B0,A)
            E=lambda u:Qe(X,u)
            r=E([0,1]);a=E(A);q=fit(E,C,f,t,r,a)
            assert q[-1].v==[1]
            chart(E,C,f,t,r,a,q)
            total+=38
        else:
            Rpoly=nmod_poly(gg,p); prod=nmod_poly([1],p)
            for fac,j in Rpoly.factor()[1]:
                d=fac.degree();mod=pm([int(k) for k in fac])
                E=fq_default_ctx(modulus=mod,fq_type='FQ_NMOD',var='r')
                r=E.gen();AR=fq_default_poly_ctx(E)
                ev=lambda ff:sum(int(u)*r**k for k,u in enumerate(ff))
                a,b=(AR([ev(v) for v in zz]) for zz in (F,G))
                assert (a.degree(),b.degree())==(5,5)
                div=a.gcd(b);assert div.degree()==1
                A=-div[0]/div[1];q=fit(E,C,f,t,r,A)
                assert q[-1]==E(1)
                chart(E,C,f,t,r,A,q)
                prod*=fac**j;total+=j*d
            assert prod==Rpoly
    assert total==228 and lead
    degree=2 if branch=='repeat' else 3
    print(f"{p}: {branch} all 6 fixed fibres, 228 degrees with checked monic degree-{degree} and unit genuine E4; lead {lead}; coefficients {dig.hexdigest()}.")
