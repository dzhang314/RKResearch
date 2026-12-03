#!/usr/bin/env python3
"""True sixth and T(x R) compatibility in the complete constant h2 zero-square exclusion."""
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

def p_add(E,a,b,sgn=1):
    out=[E(0)]*max(len(a),len(b))
    for i,u in enumerate(a):out[i]=out[i]+u
    for i,u in enumerate(b):out[i]=out[i]+sgn*u
    return out
def p_mul(E,a,b):
    out=[E(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):out[i+j]=out[i+j]+u*v
    return out
def p_sp(a,c):return [u*c for u in a]
def p_prim(C,E,a):return [E(0)]+[u*C.inv(i+1) for i,u in enumerate(a)]
def p_eval(E,a,x):
    r=E(0)
    for b in reversed(a):r=r*x+b
    return r
def p_red(E,a,b):
    r=list(a);n=len(b)-1
    while len(r)>n:
        c=r.pop();i=len(r)-n
        for j in range(n):r[i+j]=r[i+j]-c*b[j]
    return r+[E(0)]*(n-len(r))
def zflag(u):
    if isinstance(u,Qe):return not u.v
    if isinstance(u,Element):return all(zflag(v) for v in u.v)
    if isinstance(u,FElem):return u.v.is_zero()
    return u.is_zero()
def divmonic(E,a,b):
    r=list(a);n=len(b)-1
    q=[E(0)]*max(0,len(a)-n)
    while len(r)>n:
        c=r.pop();i=len(r)-n;q[i]=c
        for j in range(n):r[i+j]=r[i+j]-c*b[j]
    while q and zflag(q[-1]):q.pop()
    return q,r
def linsolve(E,rows,rhs,maxbad,balk=AssertionError):
    n=len(rows);a=[list(row)+[z] for row,z in zip(rows,rhs)]
    # A deterministic unit row choice over the entire product algebra.
    # Invertible matrices need not have an individual globally-unit entry:
    # use one row plus scalar powers of each row below, an invertible row operation.
    for i in range(n):
        got=None
        for j in range(i,n):
            try:
                d=1/a[j][i]
                a[i],a[j]=a[j],a[i]
                got=d;break
            except (AssertionError,ZeroDivisionError,ValueError):
                pass
        if got is None:
            for l in range(1,maxbad+2):
                base=[sum((a[j][k]*E(l)**(j-i) for j in range(i,n)),E(0)) for k in range(n+1)]
                try:
                    got=1/base[i];a[i]=base;break
                except (AssertionError,ZeroDivisionError,ValueError):
                    continue
        assert got is not None, "no unit pivot in the whole exact residue algebra"
        a[i]=[v*got for v in a[i]]
        for j in range(n):
            if j!=i:
                c=a[j][i]
                a[j]=[u-c*v for u,v in zip(a[j],a[i])]
    r=[a[i][-1] for i in range(n)]
    assert all(zflag(sum((u*v for u,v in zip(row,r)),E(0))-b) for row,b in zip(rows,rhs))
    return r

class D5:
    def __init__(self,E,p):self.E=E;self.p=p;self.n=len(p)-1
    def red(self,v):return p_red(self.E,v,self.p)
    def inv(self,x):
        E=self.E;n=self.n
        cols=[self.red([E(0)]*i+x) for i in range(n)]
        return linsolve(E,[[v[j] for v in cols] for j in range(n)],[E(1)]+[E(0)]*(n-1),38*n)
class Element:
    def __init__(self,X,v):self.X=X;self.v=X.red(v if isinstance(v,list) else [X.E(v) if isinstance(v,int) else v])
    def to(self,o):return o if isinstance(o,Element) else Element(self.X,o)
    def __add__(self,o):return self.to([a+b for a,b in zip(self.v,self.to(o).v)])
    __radd__=__add__
    def __neg__(self):return self.to([-v for v in self.v])
    def __sub__(self,o):return self+-self.to(o)
    def __rsub__(self,o):return self.to(o)+-self
    def __mul__(self,o):return self.to(p_mul(self.X.E,self.v,self.to(o).v))
    __rmul__=__mul__
    def __pow__(self,n):
        r=self.to(1)
        for _ in range(n):r=r*self
        return r
    def inv(self):return self.to(self.X.inv(self.v))
    def __truediv__(self,o):return self*self.to(o).inv()
    def __rtruediv__(self,o):return self.to(o)*self.inv()
class FElem:
    def __init__(self,ctx,mod,v):self.ctx=ctx;self.mod=mod;self.v=(ctx(v) if isinstance(v,list) or isinstance(v,int) else ctx([v]) if not isinstance(v,type(mod)) else v)%mod
    def to(self,o):return o if isinstance(o,FElem) else FElem(self.ctx,self.mod,o)
    def __add__(self,o):return self.to(self.v+self.to(o).v)
    __radd__=__add__
    def __neg__(self):return self.to(-self.v)
    def __sub__(self,o):return self+-self.to(o)
    def __rsub__(self,o):return self.to(o)+-self
    def __mul__(self,o):return self.to(self.v*self.to(o).v)
    __rmul__=__mul__
    def __pow__(self,n):
        v=self.to(1)
        for _ in range(n):v=v*self
        return v
    def inv(self):
        d,g,_=self.v.xgcd(self.mod)
        assert d.degree()==0, ("nonunit over fourth root",d)
        return self.to(g/d[0])
    def __truediv__(self,o):return self*self.to(o).inv()
    def __rtruediv__(self,o):return self.to(o)*self.inv()

def fourth(E,C,f,t,r,A):
    Z=(1-t)%C.p;h=r*r-4*r+1;s=-r*(r+1)/h;Dr=(2*r-1)*(2-r)
    M=5*r*r-14*r+5
    _=1/(r*(r-1)*(r+1)*h*Dr*M*A)
    q3=p_mul(E,p_mul(E,[-E(1),E(1)],[-r,E(1)]),[-s,E(1)])
    p4=[E(0)]+q3
    phi=[E(0),E(0),r/2,-(1+r)/3,E(C.inv(4))]
    ph= p_eval(E,phi,E(1))
    _=1/(ph*p_eval(E,phi,r)*p_eval(E,phi,s))
    z=ff(C,f,Z)
    FR=[int(b)*A**j for j,b in enumerate(z)]
    F=sum(FR,E(0));rho=p_sp(FR,ph/F)
    delta=p_add(E,rho,phi,-1)
    b,rem=divmonic(E,delta,q3);assert all(zflag(x) for x in rem)
    ell=[r*(1+r)/(5*Dr),-6*(1-r)**2/(5*Dr)];ka=-h/(10*Dr)
    v=p_add(E,ell,[-s]);w=p_add(E,[E(0),1-ka],ell,-1)
    E4=p_add(E,p_add(E,p_mul(E,v,p_mul(E,b,b)),p_mul(E,w,[E(0)]+b)),[E(0)]*3+[ka])
    assert len(E4)==6
    return s,p_sp(E4,1/E4[-1]),phi,p4,rho,ell

def fifth_data(E,C,f,t,r,A):
    s,m,phi,p4,rho,ell=fourth(E,C,f,t,r,A)
    AR=fq_default_poly_ctx(E);P=AR(m);K=lambda x:FElem(AR,P,x)
    w=K([E(0),E(1)])
    ph=[K(c) for c in phi];pp=[K(c) for c in p4];R=[K(c) for c in rho];L=[K(c) for c in ell]
    pw=p_eval(K,pp,w);rw=p_eval(K,R,w)
    k4=(rw-p_eval(K,ph,w))/pw
    W4=p_add(K,ph,p_sp(pp,k4))
    V0=p_add(K,p_add(K,[K(0),K(1)],L,-1),p_sp(p_add(K,L,[-K(s)]),k4))
    p5=p_mul(K,pp,[-w,K(1)]);I5=p_prim(C,K,p5);IW=p_prim(C,K,W4)
    V1=[K(0)];vv=[K(1),K(r),K(s),w]
    def basis(i):
        z=[K(1)];u=vv[i]
        for j,v in enumerate(vv):
            if j!=i:z=p_mul(K,z,p_sp([-v,K(1)],1/(u-v)))
        return z
    for i,u in enumerate(vv):
        V1=p_add(K,V1,p_sp(basis(i),p_eval(K,I5,u)/p_eval(K,R,u)))
    E5=p_add(K,p_mul(K,p5,p_add(K,IW,p_mul(K,R,V0),-1)),
               p_mul(K,p_add(K,R,W4,-1),p_add(K,I5,p_mul(K,R,V1),-1)))
    h4=p5[1:]
    m5,er=divmonic(K,E5,p_mul(K,h4,h4))
    assert all(zflag(u) for u in er) and len(m5)==6
    norm=p_sp(m5,1/m5[-1])
    return K,w,R,p5,I5,W4,V0,V1,E5,norm,vv,basis

def interp(E,t,y,newton):
    n=len(t)
    if newton:
        c=list(y)
        for k in range(1,n):
            for i in range(n-1,k-1,-1):c[i]=(c[i]-c[i-1])/(t[i]-t[i-k])
        ans=[c[-1]]
        for u,c0 in reversed(list(zip(t[:-1],c[:-1]))):
            ans=p_add(E,p_mul(E,ans,[-u,E(1)]),[c0])
        return ans
    ans=[E(0)]
    for i,u in enumerate(t):
        a=[E(1)]
        for j,v in enumerate(t):
            if i!=j:a=p_mul(E,a,p_sp([-v,E(1)],1/(u-v)))
        ans=p_add(E,ans,p_sp(a,y[i]))
    return ans

def test(E,C,f,t,r,A):
    K,w,rho,p5,I5,W4,V0,V1,E5,m5,vv,_=fifth_data(E,C,f,t,r,A)
    Y=D5(K,m5);N=lambda u:Element(Y,u)
    v=N([K(0),K(1)])
    R=[N(q) for q in rho];P5=[N(q) for q in p5]
    W=[N(q) for q in W4];V0=[N(q) for q in V0];V1=[N(q) for q in V1]
    add=lambda a,b,n=1:p_add(N,a,b,n);mul=lambda a,b:p_mul(N,a,b)
    ev=lambda a,x:p_eval(N,a,x);I=lambda a:p_prim(C,N,a)
    k5=(ev(R,v)-ev(W,v))/ev(P5,v)
    W5=add(W,p_sp(P5,k5));U0=add(V0,p_sp(V1,k5))
    p6=mul(P5,[-v,N(1)]);I6=I(p6);IW=I(W5);h5=p6[1:]
    x5=[N(x) for x in vv]+[v]
    V2=interp(N,x5,[ev(I6,u)/ev(R,u) for u in x5],direct)
    f1=add(IW,mul(R,U0),-1)
    f2=add(I6,mul(R,V2),-1)
    dr=add(R,W5,-1)
    alpha,e0=divmonic(N,dr,h5);assert len(alpha)==1 and all(zflag(q) for q in e0)
    if direct:
        E6=add(mul(p6,f1),mul(dr,f2))
        C6,e=divmonic(N,E6,mul(h5,h5));assert all(zflag(q) for q in e)
        G=add(I([N(0)]+W5),p_sp(I6,alpha[0]))
    else:
        a,e1=divmonic(N,f1,h5);b,e2=divmonic(N,f2,h5)
        assert all(zflag(q) for q in e1+e2)
        C6=add([N(0)]+a,p_sp(b,alpha[0]))
        G=I([N(0)]+R)
    V3=interp(N,x5,[ev(G,u)/ev(R,u) for u in x5],direct)
    compat,e=divmonic(N,add(G,mul(R,V3),-1),h5);assert all(zflag(q) for q in e)
    assert len(C6)==len(compat)==5
    m6=p_sp(C6,1/C6[-1])
    _=1/compat[-1]
    if direct:
        # Distinct final proof gate: original padded 4+4 Sylvester
        # invertibility, not norm multiplication in the sixth quotient.
        e=list(reversed(C6));f=list(reversed(compat))
        mat=[[N(0)]*i+e+[N(0)]*(3-i) for i in range(4)]
        mat += [[N(0)]*i+f+[N(0)]*(3-i) for i in range(4)]
        vec=[N(1)]+[N(0)]*7
        # The solver ensures every elimination pivot is a unit, so
        # the matrix itself is invertible, not merely one solvable rhs.
        sol=linsolve(N,mat,vec,25*38*7)
        assert len(sol)==8
    else:
        # Unit inversion in the entire monic sixth quotient.
        cols=[p_red(N,[N(0)]*i+compat,m6) for i in range(4)]
        mat=[[c[j] for c in cols] for j in range(4)]
        inv=linsolve(N,mat,[N(1)]+[N(0)]*3,25*38*3)
        assert all(zflag(a-b) for a,b in zip(p_red(N,p_mul(N,compat,inv),m6),[N(1)]+[N(0)]*3))

for p in (5581,202751):
    C=Fixed(p,direct);total=0;dig=sha256();lead=1
    pm=fmpz_mod_poly_ctx(p)
    for t in C.roots:
        Z=(1-t)%p;f=C.hull(tuple(u for u in C.roots if u!=t))
        assert len(f)==6 and f[-1]==1 and Z
        F,G=row_coeffs(C,f,Z)
        R0=literal(C,F,G) if direct else fast(C,F,G)
        L=remove(C,R0);lead=lead*L[-1]%p;gg=C.scale(L,C.inv(L[-1]))
        for e in gg:dig.update(int(e).to_bytes(4,"big"))
        Rpoly=nmod_poly(gg,p);prod=nmod_poly([1],p)
        for fac,j in Rpoly.factor()[1]:
            d=fac.degree()
            mod=pm([int(k) for k in fac])
            E=fq_default_ctx(modulus=mod,fq_type='FQ_NMOD',var='r')
            r=E.gen();A_ring=fq_default_poly_ctx(E)
            ev=lambda ff:sum(int(u)*r**k for k,u in enumerate(ff))
            a,b=(A_ring([ev(v) for v in zz]) for zz in (F,G))
            assert (a.degree(),b.degree())==(5,5)
            div=a.gcd(b);assert div.degree()==1
            A=-div[0]/div[1];assert a(A).is_zero() and b(A).is_zero()
            test(E,C,f,t,r,A)
            prod*=fac**j;total+=j*d
        assert prod==Rpoly
    assert total==228 and lead
    print(f"{p}: 6 fixed fibres, all 228 earlier degrees, degrees 5/5/4 in actual fourth/fifth/sixth and unit head compatibility; lead {lead}; coefficients {dig.hexdigest()}.")
