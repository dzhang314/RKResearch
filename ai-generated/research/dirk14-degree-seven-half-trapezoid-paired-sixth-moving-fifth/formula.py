#!/usr/bin/env python3
"""Literal scalar, restored-print and first six physical reverse row maps."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from math import prod
from pathlib import Path
from sympy import Matrix, Rational as Q

base=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-half-trapezoid-paired-sixth-order12"
assert sha256((base/"SHA256SUMS").read_bytes()).hexdigest()==(
    "65ca054410884de800f2f6bda8f5022c4e42efde06857dab9ac6391901f31fb2"
)
spec=spec_from_file_location("paired_order12",base/"replay.py")
fixed=module_from_spec(spec)
spec.loader.exec_module(fixed)


def fixed_data():
    e=fixed.literal()
    c,who,rho,D,dd,d=(e[k] for k in ("c","pure","rho","D","dd","d"))
    old=[1-c[i] for i in who]
    oldrho=[rho[i] for i in who]
    tr=list(D*Matrix(rho))
    tr1=list(D[:,11])
    uc=list(dd)
    vc=list(D*Matrix([x*y for x,y in zip(c,d)]))
    return locals()


def lift(q,convert):
    return {k:[convert(v) for v in q[k]] for k in ("old","oldrho","tr","tr1","uc","vc")}


def ev(poly,x):
    z=0
    for y in reversed(poly):
        z=z*x+y
    return z


def dot(x,y):
    return sum((u*v for u,v in zip(x,y)),0)


def hull(xs):
    p=[xs[0]**0]
    for x in xs:
        q=[0]*(len(p)+1)
        for i,y in enumerate(p):
            q[i]-=x*y
            q[i+1]+=y
        p=q
    return p


def omi(xs,i):
    return xs[:i]+xs[i+1:]


def dif(xs,i):
    return prod(xs[i]-x for x in omi(xs,i))


def card(xs,i,nz):
    d=nz(dif(xs,i))
    return [u/d for u in hull(omi(xs,i))]


def ints(poly,k=0):
    return sum(z/(j+k+1) for j,z in enumerate(poly))


def primitive(poly,x):
    return sum(z*x**(j+1)/(j+1) for j,z in enumerate(poly))


def solve(F,b,nz,score):
    n=len(b)
    assert len(F)==n and all(len(row)==n for row in F)
    rows=[list(u)+[v] for u,v in zip(F,b)]
    for i in range(n):
        k=max(range(i,n),key=lambda j:score(rows[j][i]))
        rows[i],rows[k]=rows[k],rows[i]
        p=nz(rows[i][i])
        rows[i]=[v/p for v in rows[i]]
        for j in range(n):
            if j!=i:
                p=rows[j][i]
                rows[j]=[v-p*w for v,w in zip(rows[j],rows[i])]
    return [row[-1] for row in rows]


def formula(st,t,r,w2,cast,nz,score):
    # x2 is an actual scalar site and the second proper chronological stage.
    O,Z=cast(1),cast(0)
    old=st["old"]
    xs=[Z,cast(Q(1,7)),w2,t,cast(Q(4,7)),cast(Q(5,7)),cast(Q(6,7))]
    V=hull(old+xs)
    live_div=nz(ints(V))
    zs=ints(V,1)/live_div
    xs.append(zs)
    sites=old+xs
    mass=[ints(card(sites,i,nz)) for i in range(13)]
    for b in mass:
        nz(b)
    wo,w=mass[:5],mass[5:]
    proper=xs[1:]
    b=hull(old)
    Bp=[ev(b,x) for x in proper]
    theta=[1/nz(Bp[i]*dif(proper,i)) for i in range(7)]

    # Exact proper cardinal injection on the seven finite moment degrees.
    kv,kxi=[Z],[Z]
    for i in range(7):
        L=card(proper,i,nz)
        kv.append(-dot([ev(L,s) for s in old],
                       [x*y for x,y in zip(wo,st["oldrho"])])/w[i+1])
        kxi.append(-ev(L,old[-1])*wo[-1]/w[i+1])
    ktau=[w[0]*dif(xs,0)/nz(wj*dif(xs,j)) for j,wj in enumerate(w)]
    R0=[q-ev(st["tr"],1-x) for q,x in zip(kv,xs)]
    R1=[q-ev(st["tr1"],1-x) for q,x in zip(kxi,xs)]
    moments=lambda R:[dot([p*x**j for p,x in zip(theta,proper)],R[1:]) for j in range(4)]
    c0,c1,c2=map(moments,(R0,ktau,R1))
    # Use fixed first three original moment rows, leaving the fourth as F0.
    tau,xi,alpha=solve([[c1[j],c2[j],-r**j] for j in range(3)],
                       [-c0[j] for j in range(3)],nz,score)
    F0=c0[3]+tau*c1[3]+xi*c2[3]-alpha*r**3
    k6=[a+tau*b+xi*c for a,b,c in zip(kv,ktau,kxi)]
    R=[a+tau*b+xi*c for a,b,c in zip(R0,ktau,R1)]

    h=[Z]+[a*(x-r)/wi for a,x,wi in zip(theta,proper,w[1:])]
    kap=xs[1]**3/(6*nz(h[1]))
    h=[kap*u for u in h]
    for u in h[1:]:
        nz(u)
    H=[u*v for u,v in zip(w,h)]
    xh=[x*u for x,u in zip(xs,h)]
    def clock(count,j):
        return [[x**k for x in xs[:count]] for k in range(j+1)]
    def target(i,j):
        return [xs[i]**(k+1)/(k+1) for k in range(j+1)]
    def new0(i,F,targets):
        return solve(F,targets,nz,score)
    A1=new0(1,clock(2,1),target(1,1))
    v=target(2,2)
    v[2]+=h[2]
    A2=new0(2,clock(3,2),v)
    cubic=[]
    marked=[]
    for i,row in enumerate((A1,A2),start=1):
        cubic.append((dot(row,[x**3 for x in xs])-xs[i]**4/4)/h[i])
        marked.append(dot(row,h)/h[i])
    l=lambda q,vs:vs[0]+(vs[1]-vs[0])*(q-xs[1])/nz(xs[2]-xs[1])
    G=[h[i]*l(xs[i],cubic) for i in range(8)]
    S=[h[i]*l(xs[i],marked) for i in range(8)]
    v=target(3,3)
    v[2]+=h[3]
    v[3]+=G[3]
    A3=new0(3,clock(4,3),v)
    # F1 is the independent true original third marked action.
    F1=dot(A3,h)/h[3]-l(xs[3],marked)
    v=target(4,3)
    v[2]+=h[4]
    v[3]+=G[4]
    A4=new0(4,clock(5,3)+[h[:5]],v+[S[4]])
    rows=[[Z],A1,A2,A3,A4]
    u,v=([ev(st[k],1-x) for x in xs] for k in ("uc","vc"))
    Z8=[u,v,R]
    Ds=[w[i]*(dot(row,[x**4 for x in xs])-xs[i]**5/5) for i,row in enumerate(rows)]
    Ts=[w[i]*dot(row,xh) for i,row in enumerate(rows)]
    def complete(v):
        return v+solve([q[5:] for q in Z8],[-dot(q,v) for q in Z8],nz,score)
    D4,T=map(complete,(Ds,Ts))
    v=target(5,4)
    v[2]+=h[5]
    v[3]+=G[5]
    v[4]+=D4[5]/w[5]
    A5=new0(5,clock(6,4)+[h[:6]],v+[S[5]])
    rows.append(A5)
    # F2 is the missing true fifth mark, with all preceding rows kept.
    F2=dot(A5,xh)-T[5]/w[5]
    return locals()
