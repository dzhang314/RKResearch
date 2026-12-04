#!/usr/bin/env python3
"""Four e-free inverse measurements, with zero, one or two actual formal marks."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import isqrt
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
if mode=="fast":
    from flint import fmpz_mod_poly_ctx,fmpz_mod_mpoly_ctx
def tr(v):
    v=list(v)
    while v and not v[-1]: v.pop()
    return v
def sc(a,z):return tr(z*v for v in a)
def add(a,b,m=1):
    r=[0]*max(len(a),len(b))
    for i,v in enumerate(a):r[i]+=v
    for i,v in enumerate(b):r[i]+=m*v
    return tr(r)
def mul(a,b):
    if not a or not b:return []
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return tr(r)
def power(a,n):
    z=[1]
    for _ in range(n):z=mul(z,a)
    return z
def mod(a,p):return tr((Q.numerator*pow(Q.denominator,-1,p))%p for Q in map(F,a))
def qdiv(a,b):
    r=tr(map(F,a));b=tr(map(F,b))
    assert b
    q=[0]*max(0,len(r)-len(b)+1)
    while len(r)>=len(b):
        i=len(r)-len(b);v=r[-1]/b[-1];q[i]=v
        for j,y in enumerate(b):r[i+j]-=v*y
        r=tr(r)
    return tr(q),r
def qg(a,b):
    while b:a,b=b,qdiv(a,b)[1]
    return sc(a,1/F(a[-1])) if a else []
def exact(a,b):
    q,r=qdiv(a,b)
    assert not r
    return q
def md(a,b,p):
    a=mod(a,p);b=mod(b,p);assert b
    q=[0]*max(0,len(a)-len(b)+1)
    h=pow(b[-1],-1,p)
    while len(a)>=len(b):
        i=len(a)-len(b);v=a[-1]*h%p;q[i]=v
        for j,y in enumerate(b):a[i+j]=(a[i+j]-v*y)%p
        a=tr(a)
    return tr(q),a
def gcd(a,b,p):
    a,b=mod(a,p),mod(b,p)
    if mode=="fast":
        C=fmpz_mod_poly_ctx(p)
        return [int(c) for c in C(a).gcd(C(b)).coeffs()]
    while b:a,b=b,md(a,b,p)[1]
    return mod(sc(a,pow(a[-1],-1,p)),p) if a else []
def ev(a,x,p):
    v=0
    for c in reversed(a):v=(v*x+c)%p
    return v
def syldet(a,b,p):
    n,m=len(a)-1,len(b)-1
    assert n==m==4
    z=[[0]*i+list(reversed(a))+[0]*(m-i-1) for i in range(m)]
    z += [[0]*i+list(reversed(b))+[0]*(n-i-1) for i in range(n)]
    d=1
    for i in range(n+m):
        j=next((j for j in range(i,n+m) if z[j][i]),None)
        if j is None:return 0
        if j!=i:z[i],z[j]=z[j],z[i];d=-d
        h=z[i][i];inv=pow(h,-1,p);d=d*h%p
        for j in range(i+1,n+m):
            h=z[j][i]*inv%p
            if h:
                for k in range(i+1,n+m):z[j][k]=(z[j][k]-h*z[i][k])%p
    return d
def rx(a,b,cap,p):
    a,b=[[mod(c,p) for c in zs] for zs in (a,b)]
    if mode=="fast":
        C=fmpz_mod_mpoly_ctx.get(("x","t"),modulus=p)
        make=lambda v:C.from_dict({(j,i):c for i,r in enumerate(v) for j,c in enumerate(r) if c})
        pp=make(a).resultant(make(b),"t").to_dict()
        assert all(j==0 for i,j in pp)
        return [int(pp.get((i,0),0)) for i in range(max(i for i,j in pp)+1)]
    y=[syldet([ev(c,i,p) for c in a],[ev(c,i,p) for c in b],p) for i in range(cap+1)]
    v=[];stem=[1]
    for i in range(cap+1):
        v=mod(add(v,sc(stem,y[0])),p)
        y=[(b-a)%p for a,b in zip(y,y[1:])]
        if i<cap:stem=mod(sc(mul(stem,[-i,1]),pow(i+1,-1,p)),p)
    return v

x=[0,1];q=[1,-4,1];l=[-1,1];h=[5,-14,5];e=[-2,1];g=[-1,2];r=[1,1];S6=[2,-10,21,-30,21,-10,2]
D=[1,-27,225,-825,1485,-1287,429]
def product(*polys):
    r=[1]
    for p in polys:r=mul(r,p)
    return r
N=[[1],x,sc(mul(x,r),-1),sc(product(x,e,r,g),-1)]
M=[[1],[1],q,product(l,l,q)]
RP=[[1],mul(power(x,3),e),product(power(x,3),e,power(r,2),h),
    product(power(x,3),power(e,3),power(r,2),power(g,2),h,S6)]
RQ=[[1],sc(g,-1),power(q,4),product(power(l,10),power(q,4))]
fixed_guard=product(x,l,e,g,r,q,h,S6,[1,-3,1],[3,-9,7,-4,1],[1,-4,7,-9,3])
def modF(A,B,p):
    w,z=md(D,mul([-A,1],[-B,1]),p)
    assert not z and len(w)==5 and w[-1]==429%p
    return w

def roots(p,rs):
    assert all(p%i for i in range(2,isqrt(p)+1))
    assert all(rs) and len(set(rs))==6
    assert mod(sc(product(*[[-a,1] for a in rs]),429),p)==mod(D,p)

p=131
AR=[4,12,27,105,120,128]
roots(p,AR)
common=product(power(x,12),power(l,4),power(r,2))
ZQ=[[1],RQ[1],[1],power(l,2)]
for A,B in combinations(AR,2):
    f=modF(A,B,p)
    E=[]
    for i in (1,2,3):
        G=[sc(add(product(ZQ[i],power(N[i],n),power(M[i],4-n)),RP[i],-1),fn)
           for n,fn in enumerate(f)]
        assert max(map(len,G))<=(5,8,18)[i-1]+1
        E.append(G)
    out=[]
    for ((a,b),cap) in zip(combinations(E,2),(52,92,104),strict=True):
        R=rx(a,b,cap,p);assert len(R)==cap+1
        u,r0=md(R,common,p)
        assert not r0
        out.append(u)
    assert gcd(gcd(out[0],out[1],p),out[2],p)==[1]
print("No early marks: 15 fixed pairs, full resultant degrees 52/92/104, and only the three universally forbidden common factors.")

def red(a,b):
    z=qg(a,b);assert z
    return exact(a,z),exact(b,z)
def supported(poly,guard):
    while len(poly)>1:
        g=qg(poly,guard)
        assert len(g)>1
        poly=exact(poly,g)
    assert poly
def forms(k,i,j):
    coefficients=[]
    for n in range(5):
        a,b=red(product(RQ[i],power(N[i],n)),product(RP[i],power(M[i],n)))
        c,d=red(product(RQ[j],power(N[j],n)),product(RP[j],power(M[j],n)))
        num,den=red(mul(add(mul(a,d),mul(b,c),-1),power(M[k],n)),
                    product(b,d,power(N[k],n)))
        supported(den,fixed_guard)
        coefficients.append((num,den))
    L=[1]
    for _,d in coefficients:L=exact(mul(L,d),qg(L,d))
    X=[mul(a,exact(L,b)) for a,b in coefficients]
    content=[]
    for c in X:content=qg(content,c)
    supported(content,fixed_guard)
    return [exact(a,content) for a in X]
one_mark=[]
for k in range(4):
    i,j,h0=[i for i in range(4) if i!=k]
    one_mark.append((forms(k,j,i),forms(k,h0,i)))
for A,B in permutations(AR,2):
    f=modF(A,B,p)
    def expr(F):
        a=[]
        for n,(fn,cn) in enumerate(zip(f,F,strict=True)):
            a=mod(add(a,sc(cn,fn*pow(A,n,p))),p)
        return a
    for k,(l1,l2) in enumerate(one_mark):
        e1,e2=expr(l1),expr(l2)
        assert max(map(len,l1))-1==(7,7,8,14)[k]
        assert len(e1)-1==(7,7,8,14)[k]
        assert gcd(e1,e2,p)==[1]
print("One early mark: all 120 ordered-root/position places excluded by the two actual quartic-ratio equalities.")

p=14759
AR=[1895,3410,4523,10237,11350,12865]
roots(p,AR)
for A,B in permutations(AR,2):
    f=modF(A,B,p)
    for (k,j),degree in zip(combinations(range(4),2),(1,2,4,2,4,2),strict=True):
        a,b=red(mul(M[k],N[j]),mul(N[k],M[j]))
        supported(qg(mul(M[k],N[j]),mul(N[k],M[j])),fixed_guard)
        P=mod(add(sc(a,A),sc(b,B),-1),p)
        assert len(P)==degree+1 and gcd(P,fixed_guard,p)==[1]
        def evalratio(s):
            n=sc(mul(M[k],N[s]),A);d=mul(N[k],M[s]);z=[]
            for i,c in enumerate(f):z=add(z,sc(mul(power(n,i),power(d,4-i)),c))
            return mul(RQ[s],z),mul(RP[s],power(d,4))
        s,l0=[i for i in range(4) if i not in (k,j)]
        a,b=evalratio(s); c,d=evalratio(l0)
        assert gcd(P,add(mul(a,d),mul(b,c),-1),p)==[1]
print("Two early marks: all 180 ordered-root/position places excluded, with every physical denominator a unit.")
