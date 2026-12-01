#!/usr/bin/env python3
"""Characteristic-zero universal degree and r-adic certificates for the RRR outer norm."""
from ast import literal_eval
from fractions import Fraction as F
from pathlib import Path
from math import comb

here = Path(__file__).parent
INPUT_A=here/'quintic.txt'
INPUT_QU=here/'primitives.txt'
def p(x):
    if isinstance(x,(int,F)):x=[x]
    x=list(map(F,x))
    while x and x[-1]==0:x.pop()
    return tuple(x)
O,Z=p(1),p(0)
r=p([0,1])
def add(u,v,s=1):
    return p((u[j] if j<len(u) else 0)+s*(v[j] if j<len(v) else 0) for j in range(max(len(u),len(v))))
def mul(u,v):
    if not u or not v:return Z
    a=[F(0)]*(len(u)+len(v)-1)
    for i,x in enumerate(u):
        for j,y in enumerate(v):a[i+j]+=x*y
    return p(a)
def sc(u,c):return p(x*c for x in u)
def sub(u,v):return add(u,v,-1)
def powp(u,n):
    v=O
    while n:
        if n&1:v=mul(v,u)
        u=mul(u,u)
        n>>=1
    return v
def div(u,v):
    assert v
    a=list(u);q=[F(0)]*max(0,len(a)-len(v)+1)
    while len(a)>=len(v):
        j=len(a)-len(v);c=a[-1]/v[-1];q[j]=c
        for i,x in enumerate(v):a[i+j]-=c*x
        while a and a[-1]==0:a.pop()
    return p(q),p(a)
def quo(u,v):
    q,e=div(u,v);assert not e,(u,v,e)
    return q
def mod(u,v):return div(u,v)[1]
def egcd(u,v):
    a,b=O,Z
    while v:
        q,e=div(u,v);u,v=v,e
        a,b=b,sub(a,mul(q,b))
    if not u:return u,a
    return sc(u,1/u[-1]),sc(a,1/u[-1])
def gcd(u,v):return egcd(u,v)[0]
def inv(u,f):
    g,a=egcd(u,f);assert g==O
    return mod(a,f)
def at(u,t):
    v=F(0)
    for c in u[::-1]:v=t*v+c
    return v
def lin(t):return p((-t,1))
def order(u,f):
    if not u:return 999
    ans=0
    while True:
        a,e=div(u,f)
        if e:return ans
        ans+=1;u=a

def polys(A):
    A=list(A)
    while A and not A[-1]:A.pop()
    return tuple(A)
def p_add(A,B,s=1):
    return polys(add(A[j] if j<len(A) else Z,B[j] if j<len(B) else Z,s) for j in range(max(len(A),len(B))))
def p_mul(A,B):
    if not A or not B:return ()
    C=[Z]*(len(A)+len(B)-1)
    for i,u in enumerate(A):
        for j,v in enumerate(B):C[i+j]=add(C[i+j],mul(u,v))
    return polys(C)
def p_sc(A,c):return polys(mul(u,c) for u in A)
def p_quo(A,B):
    C=[Z]*max(0,len(A)-len(B)+1)
    while len(A)>=len(B):
        j=len(A)-len(B);c=quo(A[-1],B[-1]);C[j]=c
        A=p_add(A,(Z,)*j+p_sc(B,c),-1)
    assert not A
    return polys(C)

def rem_eval(A,n,d,N,f):
    # Homogeneous eval of degree N at n/d; all arithmetic is exact mod f.
    acc=Z
    for j,a in enumerate(A):acc=mod(add(acc,mul(mul(a,powp(n,j)),powp(d,N-j))),f)
    return acc
def shift(A,t,f):
    return tuple(mod(sum_p(mul(sc(A[k],comb(k,i)),powp(t,k-i)) for k in range(i,len(A))),f) for i in range(len(A)))
def sum_p(seq):
    ans=Z
    for x in seq:ans=add(ans,x)
    return ans

A=tuple(map(p,literal_eval(INPUT_A.read_text())))
q,v=(tuple(map(p,Q)) for Q in literal_eval(INPUT_QU.read_text()))
H=p((1,-4,1))
D=p((0,1,1))
G=sc(D,-1)
T=p((1,-1,1))
M=p((5,-14,5))
J=p((3,-7,3))
Kg=p((1,-3,1))
S=p((6291,-94751,631273,-2452782,6172683,-10574451,12623538,-10574451,6172683,-2452782,631273,-94751,6291))
C1=p((-1,4,-6,7))
Cr=p((-7,6,-4,1))
Czg=Kg
Cz7=p((7,-22,7))
g0=mul(mul(mul(lin(2),powp(lin(1),2)),sc(lin(F(1,2)),2)),p((1,8,1)))
C=mul(mul(lin(-1),lin(2)),lin(F(1,2)))  # monic version, scalar 1/2 allowed
d=p_mul(p_mul((p(-1),O),(sc(r,-1),O)),(D,H))
d0=mul(sc(lin(F(1,2)),2),lin(2)) # (2r-1)(r-2)
ps=tuple(mul(sc(u,F(1,12)),powp(lin(-1),2)) for u in [g0,sc(mul(powp(lin(1),2),T),3),sc(T,2),p(3)])
register=[]
un=[]
vn=[]
for j in range(5):
    u=(Z,)*j+(sc(mul(d0,powp(D,4-j)),F(1,12)),)
    v0=p_sc((sc(r,-1),O),mul(sc(lin(2),-1),powp(D,4-j)))
    v1=p_sc((p(-1),O),mul(mul(r,sc(lin(F(1,2)),2)),powp(lin(-1),4-j)))
    vj=tuple(quo(n,lin(1)) for n in p_add(v0,v1,-1))
    un.append(u);vn.append(vj)
    register.append(p_add(p_mul(q,u),p_mul((Z,Z)+v,vj),-1))
gam=[]
for j in range(4):
    B=p_quo(p_add(register[j],p_sc(register[4],ps[j]),-1),d)
    B=tuple(quo(b,C) for b in B)
    assert len(B)==5 and max(map(len,B))<=12-2*j
    gam.append(B)
assert len(A)==6 and max(map(len,A))==13
assert all(len(t)<=2*(4-j)+1 for j,t in enumerate(ps))
assert max(len(t) for B in (A,q,v,*gam,*un,*vn) for t in B)>0
assert all(x.denominator%202751 and x.denominator%202987 for B in (A,q,v,ps,*gam,*un,*vn) for t in B for x in t)
assert all(gcd(f,p(j*f[j] for j in range(1,len(f))))==O
           for f in (r,lin(-1),lin(2),lin(F(1,2)),M,J,Kg,S))
assert all(gcd(f,g)==O for j,f in enumerate((r,lin(-1),lin(2),lin(F(1,2)),M,J,Kg,S))
           for g in (r,lin(-1),lin(2),lin(F(1,2)),M,J,Kg,S)[:j])
print('universal exact old-clock and ratio content divisions; weighted degree 11 and outer bound 412')
assert order(A[-1],r)==0
assert all(order(a,r)+j>=4 for j,a in enumerate(A))
assert all(order(a,r)+k>=4 for B in gam for k,a in enumerate(B))
print('r^64 dilation')
f=lin(-1)
Am=p(at(a,-1) for a in A)
assert len(Am)==5 and Am[:2]==(0,0) and Am[2]!=0 and not Am[3]
der=tuple(j*Am[j] for j in range(1,5))
assert gcd(Am[2:],p(j*Am[j+2] for j in range(1,3)))==O
assert order(A[5],f)>=1
assert order(A[0],f)>=2 and order(A[1],f)>=1
assert all(order(t,f)>=2 for t in ps)
assert all(order(a,f)+k+F(j,2)>=3 for j,B in enumerate(gam) for k,a in enumerate(B))
assert all(order(a,f)+F(j,2)>=F(3,2) for j,B in enumerate(gam) if j for a in B)
assert all(order(a,f)>=1 for a in gam[0])
W=p(at(quo(a,f),-1) for a in gam[0])
assert mod(W,Am[2:])==Z
assert all(order(gam[j][k],f)+F(4-k,2)+F(j,2)>=1 for j in range(4) for k in range(5))
print('(r+1)^40 by normalized zero, simple, and infinite clauses')
for f in (lin(2),lin(F(1,2))):
    assert order(A[0],f)>=1 and order(A[1],f)==0
    for B in gam:
        assert not mod(sub(mul(B[0],A[1]),mul(B[1],A[0])),powp(f,2))
print('(r-2)^8(2r-1)^8 simple zero lifts')
for f in (M,J):
    assert order(A[5],f)>=2 and order(A[4],f)>=1 and gcd(A[3],f)==O
    assert all(order(B[4],f)>=1 for B in gam)
    if f==J:continue
    n=sc(quo(A[4],f),-1);den=sc(A[3],2)
    assert gcd(den,f)==O
    B=tuple(quo(mul(A[5-i],powp(f,i)),powp(f,2)) for i in range(6))
    assert gcd(B[2],f)==O and all(order(a,f)>=1 for a in B[3:])
    assert not rem_eval(B,n,den,5,powp(f,2)),'M^2 translated constant'
    assert not rem_eval(tuple(sc(B[i],i) for i in range(1,6)),n,den,4,f)
    for gm in gam:
        grev=tuple(quo(mul(gm[4-i],powp(f,i)),f) for i in range(5))
        assert not rem_eval(grev,n,den,4,f)
print('M^16 with exact second-order centering at infinity; J^8 by first-order infinity')
assert order(A[0],Kg)>=1 and gcd(A[1],Kg)==O
assert all(order(B[0],Kg)>=1 for B in gam)
print('golden-ratio power 4 by exact simple zero')
def mandiv(U,V,f):
    U=list(U);B=inv(V[-1],f);ans=[Z]*max(0,len(U)-len(V)+1)
    while len(U)>=len(V):
        j=len(U)-len(V);q=mod(mul(U[-1],B),f);ans[j]=q
        for k,a in enumerate(V):U[j+k]=mod(sub(U[j+k],mul(q,a)),f)
        while U and not U[-1]:U.pop()
    return polys(ans),polys(U)
S2=powp(S,2)
P,Q=tuple(mod(c,S) for c in q),tuple(mod(c,S) for c in v)
assert gcd(P[-1],S)==gcd(Q[-1],S)==O
while Q:P,Q=Q,mandiv(P,Q,S)[1]
assert len(P)==2 and gcd(P[1],S)==O
t=mod(mul(sc(P[0],-1),inv(P[1],S)),S)
assert all(gcd(tn,S)==O for tn in (t,sub(t,O),sub(t,r),sub(mul(H,t),G)))
as0=shift(A,t,S2)
assert not as0[0] and not mod(as0[1],S)
assert gcd(as0[2],S)==O
assert all(not mod(shift(B,t,S)[0],S) for B in gam)
AA,res=mandiv(tuple(mod(a,S) for a in A),(powp(t,2),sc(t,-2),O),S)
assert len(AA)==4 and not res and gcd(AA[-1],S)==O
assert all(a.denominator % prime for b in (t,*AA) for a in b for prime in (202751,202987))
print('S^8 from the unique exact algebraic double root; coefficient-square to second order')
