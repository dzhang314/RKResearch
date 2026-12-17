#!/usr/bin/env python3
"""Shared five-row obstructions for real width-15 SDIRK10 at five Gauss labels."""
from fractions import Fraction
from math import isqrt
from sys import argv

assert __debug__
P=(-1,30,-210,560,-630,252)

def ev(f,x):
    return sum(a*x**j for j,a in enumerate(f))

for l,r in ((46,47),(230,231)):
    assert ev(P,Fraction(l,1000))*ev(P,Fraction(r,1000))<0

p=211
nodes=(55,82,106,130,157)
q=lambda a:a%p
inv=lambda a:pow(a%p,-1,p)
dot=lambda a,b:sum(x*y for x,y in zip(a,b))%p
trans=lambda A:list(map(list,zip(*A)))
half=inv(2)
def place(prime,mesh):
    global p,nodes,half
    p,nodes=prime,mesh
    assert p>5 and all(p%d for d in range(2,isqrt(p)+1))
    half=inv(2)
    assert P[-1]%p and half in nodes and len(set(nodes))==5
    assert all(a and q(1-a) in nodes and ev(P,a)%p==0 for a in nodes)
    assert all(ev([j*a for j,a in enumerate(P) if j],x)%p for x in nodes)

def solve(A,b):
    R=[[q(x) for x in row]+[q(z)] for row,z in zip(A,b)]
    n=len(R)
    assert len(b)==n and all(len(w)==n+1 for w in R)
    for k in range(n):
        j=next(j for j in range(k,n) if R[j][k])
        R[j],R[k]=R[k],R[j]
        tt=inv(R[k][k])
        R[k]=[q(tt*a) for a in R[k]]
        for j in range(n):
            if j!=k:
                R[j]=[q(b-R[j][k]*a) for a,b in zip(R[k],R[j])]
    return [r[-1] for r in R]

def det(A):
    M=[row[:] for row in A]
    u=1
    for k in range(len(M)):
        j=next((i for i in range(k,len(M)) if M[i][k]),-1)
        if j==-1:
            return 0
        if j!=k:
            u=-u
            M[j],M[k]=M[k],M[j]
        u=q(u*M[k][k])
        d=inv(M[k][k])
        for j in range(k+1,len(M)):
            t=q(M[j][k]*d)
            M[j]=[q(b-t*a) for a,b in zip(M[k],M[j])]
    return q(u)

def syl(f,g):
    a,b=len(f)-1,len(g)-1
    assert f[-1] and g[-1]
    return det([[0]*i+w+[0]*(d-1-i) for w,d in ((f,b),(g,a)) for i in range(d)])

def deflate(f,a):
    # Exact monic factor checked in the residue as well as proved analytically.
    assert len(f)==3 and q(ev(f,a))==0
    return [q(f[1]+a*f[2]),f[2]]

def fifth_rows(clocks,arithmetic):
    ga=clocks[0]
    assert ga and len(set(clocks))==3
    _,y,z=[q(c*inv(ga)) for c in clocks]
    u=q(y-1)
    kap=q(1+2*u-u*u)
    H=q(-2+u+4*u*u-u**3)
    assert kap and (not arithmetic or H)
    assert z==q(2*y-1 if arithmetic else 4-y)
    a=q((3*u-2)*inv(H)) if arithmetic else 0
    t=q(2*u*a)
    G=[q(-1+a*(1+u)),q(2-a*(2+u)),q(-half+a)]
    mu=[q(a-b) for a,b in zip([0]+[q(g*inv(j+1))for j,g in enumerate(G)],G+[0])]
    v3=[1,y,z]
    g3=[q(ev(G,x))for x in v3]
    assert u and kap and all(g3)
    assert len(set(v3))==3 and g3[:2]==[half,kap*half%p]
    L3=[[1,0,0,0],[u,1,0,0],[q(z-1-t),t,1,0]]
    xx=[q(x*inv(ga))for x in nodes]
    assert all(q(ev(mu,x)) for x in xx)
    def h(x):
        return q(1+(x-1)*inv(kap))
    def d(x):
        return q(2*inv(3)*(x+h(x)))
    output=[]
    for v in xx:
        B=q(h(v)-(G[1]+1)-G[2]*d(v))
        assert B
        gv=q(ev(mu,v)*inv(B))
        assert gv
        if v in v3:
            assert gv==g3[v3.index(v)]
            continue
        strict=solve([[x**k for x in v3]for k in range(3)],
                     [v-1, v*v*half-v+gv, v**3*inv(3)-v*v+d(v)*gv])
        L4=L3+[strict+[1]]
        x4=v3+[v]
        g4=g3+[gv]
        assert all(dot(r,[1]*4)==x for r,x in zip(L4,x4))
        assert all(q(dot(r,x4)-x*x*half)==g for r,x,g in zip(L4,x4,g4))
        assert all(dot(r,g4)==q(h(x)*g) for r,x,g in zip(L4,x4,g4))
        x2=[q(x*x) for x in x4]
        assert all(q(dot(r,x2)-x**3*inv(3))==q(d(x)*g) for r,x,g in zip(L4,x4,g4))
        x3=[q(x**3) for x in x4]
        xg=[q(x*g) for x,g in zip(x4,g4)]
        V=[[1,x,x*x%p,g] for x,g in zip(x4,g4)]
        assert det(V)
        e=solve(V,[q((dot(r,x3)-x**4*inv(4))*inv(g)) for r,x,g in zip(L4,x4,g4)])
        f=solve(V,[q(dot(r,xg)*inv(g)) for r,g in zip(L4,g4)])
        vals=[]
        for w in xx:
            A=solve(trans(V),[w-1,w*w*half-w,w**3*inv(3)-w*w,0])
            D=solve(trans(V),[0,1,d(w),h(w)-1])
            r0=[q(dot(A,x3)+w**3-w**4*inv(4)),
                q(dot(D,x3)-ev(e[:3],w)),q(-e[3])]
            r1=[dot(A,xg),q(w+dot(D,xg)-ev(f[:3],w)),q(-f[3])]
            assert r0[2] and r1[2]
            if w in x4:
                g=g4[x4.index(w)]
                r0,r1=deflate(r0,g),deflate(r1,g)
            r=syl(r0,r1)
            assert r
            vals.append(r)
        output.append((ga,v,vals))

    return output

def five_gauss():
    place(211,(55,82,106,130,157))
    rows=[]
    for ga in nodes:
        if ga!=half:
            rows.extend(fifth_rows((ga,half,q(1-ga)),True))
    assert rows==[
        (55,13,[52,196,75,158,42]), (55,175,[118,124,98,128,2]),
        (82,65,[5,162,35,206,37]), (82,128,[181,136,126,51,184]),
        (130,41,[132,78,128,22,205]), (130,71,[19,101,37,85,141]),
        (157,61,[58,95,128,59,134]), (157,107,[190,152,133,120,21]),
    ]
    print("Width15 five-Gauss: 8 actual forward prefix frames, 40 padded fifth-row determinants")
    print("Gauss roots at p211:", nodes, "; forward prefix/resultant table:", rows)

def early_outsider():
    place(1579,(403,772,790,808,1177))
    counts=[]
    products=[]
    for arithmetic in (False,True):
        for missing in range(3):
            frames=candidates=0
            product=1
            for a in nodes:
                for b in nodes:
                    if a==b:
                        continue
                    # The only three-Gauss arithmetic progression has
                    # midpoint 1/2 and reflected endpoints.
                    if arithmetic:
                        if ((missing==0 and a==half) or
                            (missing==1 and q(a+b)==1) or
                            (missing==2 and b==half)):
                            continue
                    data=iter((a,b))
                    clocks=[next(data) if i!=missing else None for i in range(3)]
                    if arithmetic:
                        x=(2*a-b,(a+b)*half,2*b-a)[missing]
                    else:
                        x=((a+b)*inv(4),4*a-b,4*a-b)[missing]
                    clocks[missing]=q(x)
                    assert clocks[missing] not in nodes and clocks[0]
                    frames+=1
                    lifted=fifth_rows(clocks,arithmetic)
                    assert len(lifted)==3
                    for _,_,r in lifted:
                        assert len(r)==5
                        candidates+=len(r)
                        for item in r:
                            product=q(product*item)
            assert (frames,candidates)==((16,240) if arithmetic else (20,300))
            counts.append((frames,candidates))
            products.append(product)
    assert sum(i for i,j in counts)==108 and sum(j for i,j in counts)==1620
    print("Width15 one early non-Gauss: 108 actual forward triples, 1620 padded fifth-row determinants")
    print("Gauss roots at p1579:",nodes,"; zero-tap/AP counts and products:",counts,products)

if "--early-outsider" in argv[1:]:
    early_outsider()
else:
    five_gauss()
