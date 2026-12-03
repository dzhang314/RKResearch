#!/usr/bin/env python3
"""Exact marked-fourth scale resultant and degree-protected prior pure exits."""
from fractions import Fraction as F
from hashlib import sha256
import json,sys
from direct_rf import R, trim, mul, add
from direct_number import D,K,kres,ktrim,kadd,pat,pmul,pscale,pexact
assert sys.argv[1:] in (["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
if not direct:
    import flint as L
X=R([0,1]); q=X*X-4*X+1; ds=5*X*X-14*X+5; Y=-X*(X+1)/q
rx=X**3*(X-2)/(1-2*X)
ry=X**3*(X-2)*(X+1)**2*ds/q**4
H=2*(X-1)**2*q; N=-X*(X+1)*(3*X*X-7*X+3)
G=3*X*X-7*X+3; golden=X*X-3*X+1
excluded=(X**22*(X-2)**7*(X-1)**8*(X+1)**3).p

def bands(z,rz,guard,exc):
    B,C=[],[]
    for i in range(6):
        b=guard*(z**i-rz*z)/exc
        c=guard*(rz-z**i)/exc
        assert b.q==c.q==(1,) and all(v.denominator==1 for v in b.p+c.p)
        B.append(b.p); C.append(c.p)
    return B,C
b1,c1=bands(X,rx,1-2*X,X-1)
b2,c2=bands(Y,ry,q**5,(X-1)*(2*X-1))
assert [max(map(len,z)) for z in (b1,c1,b2,c2)]==[6,6,9,9]
assert R(b1[5])==-2*X**4*(X+1)
assert R(b2[5])==2*X**4*(X-5)*(X+1)**3

def fixed6(P,Q):
    P,Q=ktrim(P),ktrim(Q)
    if not P or not Q:return K()
    m,n=len(P)-1,len(Q)-1
    if m<6 and n<6:return K()
    r=kres(P,Q)
    if m<6:
        r=r*Q[-1]**(6-m)
        # The sign is (-1)^((6-m)*6), always +.
    if n<6:r=r*P[-1]**(6-n)
    return r

if direct:
    a=K([0,1]); f=[K(D[i+1:]) for i in range(6)]
    def fix(B,C,x):
        out=[K() for _ in range(7)]
        for i in range(6):
            out[i]=out[i]+a*f[i]*pat(C[i],x)
            out[i+1]=out[i+1]+f[i]*pat(B[i],x)
        return out
    vals=[fixed6(fix(b1,c1,x),fix(b2,c2,x)) for x in range(79)]
    poly=[]; basis=(F(1),); n=0
    while vals:
        poly=kadd(poly,[vals[0]*e for e in basis])
        vals=[v-u for u,v in zip(vals,vals[1:])]
        n+=1
        if vals:basis=pscale(pmul(basis,trim([1-n,1])),F(1,n))
    Q=[trim(c.p[i] if i<len(c.p) else 0 for c in poly) for i in range(6)]
else:
    m=L.fmpz_mpoly_ctx.get(('t','x','a'),'lex')
    t,x,a=m.gens()
    f=[sum(int(D[j])*a**(j-i-1) for j in range(i+1,7)) for i in range(6)]
    def ev(v):
        return sum(int(c)*x**i for i,c in enumerate(v))
    def form(B,C):
        return sum(t**i*f[i]*(t*ev(B[i])+a*ev(C[i])) for i in range(6))
    ps=form(b1,c1).resultant(form(b2,c2),'t')
    layer={}
    for (i,j,k),v in ps.to_dict().items():
        assert i==0
        layer.setdefault(j,[0]*(ps.degrees()[2]+1))[k]=int(v)
    mod=L.fmpq_poly([int(v) for v in D])
    Q=[L.fmpq_poly() for _ in range(6)]
    for j,coeff in layer.items():
        for k,e in enumerate(L.fmpq_poly(coeff)%mod):
            Q[k]+=L.fmpq_poly([0]*j+[e])
    Q=[trim(F(str(v)) for v in c) for c in Q]
assert max(map(len,Q))==79 and len(excluded)==41
out=[pexact(p,excluded) for p in Q]
assert max(map(len,out))==39
assert all(pmul(p,excluded)==z for p,z in zip(out,Q))
def cj(P):
    return sha256(json.dumps([[str(v) for v in seq] for seq in P],
                             separators=(',',':')).encode()).hexdigest()
print("Original degree 78, exact removed degree 40, residual degree 38, coefficient SHA256",cj(out))

def fp_at(Fs,a,p):
    def f(v):return (v.numerator*pow(v.denominator,-1,p))%p
    def ev(v):
        r=0
        for z in reversed(v):r=(a*r+f(z))%p
        return r
    return [ev([s[j] if j<len(s) else F(0) for s in Fs]) for j in range(39)]
gp=[(H**i*N**(5-i)*(H*R(b1[i])+N*R(c1[i]))).p for i in range(6)]
def gp_at(a,p):
    def f(v):return (v.numerator*pow(v.denominator,-1,p))%p
    fs=[sum(int(D[j])*pow(a,j-i-1,p) for j in range(i+1,7))%p for i in range(6)]
    return [sum(fs[i]*pow(a,i+1,p)*f(z[j]) for i,z in enumerate(gp) if j<len(z))%p
            for j in range(max(map(len,gp)))]

def dgcd(a,b,p):
    def fixed(v):
        v=[z%p for z in v]
        while v and v[-1]==0:v.pop()
        return v
    a,b=fixed(a),fixed(b)
    while b:
        u=pow(b[-1],-1,p)
        while len(a)>=len(b):
            n=len(a)-len(b); c=a[-1]*u%p
            for j,s in enumerate(b):a[n+j]=(a[n+j]-c*s)%p
            while a and not a[-1]:a.pop()
        a,b=b,a
    return len(a)-1

for p in (1237,1361):
    if direct:
        roots=[a for a in range(p) if sum(int(v)*pow(a,j,p) for j,v in enumerate(D))%p==0]
        deg=lambda a,b:dgcd(a,b,p)
    else:
        ctx=L.fmpz_mod_poly_ctx(p)
        fac=ctx(list(map(int,D))).factor()[1]
        assert all(n==1 and f.degree()==1 for f,n in fac)
        roots=sorted(int(-f[0]*pow(int(f[1]),-1,p))%p for f,n in fac)
        deg=lambda a,b:ctx(a).gcd(ctx(b)).degree()
    assert len(roots)==6 and len(set(roots))==6 and 429%p
    receipts=[]
    for a in roots:
        s=fp_at(out,a,p); assert len(s)==39 and s[-1]!=0
        ds1=[i*c%p for i,c in enumerate(s) if i]
        ans=[deg(s,h) for h in (ds1,list(map(int,G.p)),gp_at(a,p),list(map(int,golden.p)))]
        assert ans==[0,0,0,0],(p,a,ans)
        receipts.append(s[-1])
    print(f"p={p}: all six split embeddings preserve degree 38 and the four gcds are one; leading residues {receipts}.")
