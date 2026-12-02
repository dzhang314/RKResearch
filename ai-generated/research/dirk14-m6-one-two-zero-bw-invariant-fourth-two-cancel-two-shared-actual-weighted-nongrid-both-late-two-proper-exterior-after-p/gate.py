#!/usr/bin/env python3
"""True first exterior after the second signed copy; both proper-cut placements."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import combinations,permutations
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType

assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(s).resolve() for s in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-two-proper-no-exterior'))
src=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
         sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
T=parse(src.read_text(),filename=str(src))
assert isinstance(T.body[-1],For) and not any(isinstance(n,For) for n in T.body[:-1])
C=ModuleType('earliest_nongrid_clocks'); C.__file__=str(src)
exec(compile(Module(body=T.body[:-1],type_ignores=T.type_ignores),str(src),'exec'),C.__dict__)
A,E,RR,O=C.A,C.E,C.RR,C.O
assert C.direct==direct

def first_outside(K,info):
    x,S,ds,H,K1,L4,L5,l6,k2=info
    z=K(1)
    a,b=(t for t in S if t!=z)
    if direct:
        q=x*prod(x-t for t in S)
        J2=L5+q[3]*L4+q[2]
    else:
        J2=L5-(z+a+b)*L4+a+b+a*b
    assert J2(z)==K(0) and J2.degree()==2
    xi=-z-J2[1]/J2[2]
    assert J2(xi)==K(0) and xi not in S
    if direct:
        assert all((xi-t).inverse()*(xi-t)==1 for t in S)
    G=A.row(K,S,(K(0),K(1),L4(xi)))
    assert sum(t**4*g for t,g in zip(S,G))==L5(xi)
    Ls=sum(t**5*g for t,g in zip(S,G))
    Ks=xi*(K1-H)(xi)+sum(D*(t-z)*(t-xi)*g for t,D,g in zip(S,ds,G))
    ts=S+(xi,)
    return xi,A.interp(ts,tuple(l6)+(Ls,),x),A.interp(ts,tuple(k2)+(Ks,),x)

def exterior_before_c(K,R,s,info,ghost):
    x,ns,ds,H,K1,L4,L5,l6,k2=info
    xi,L6,Kz=ghost
    z=K(1)
    ts=ns+(s,)
    r0=(s**2/2,s**3/3,s**4/4,s**5/5)
    r1=(K(0),K(1),L4(s),L5(s))
    m=(s-z)*(s-xi)
    value=(Kz-xi*(K1-H))(s)
    def primitive(T):return sum(d*(t-z)*(t-xi)*w for t,d,w in zip(ns,ds,T))
    if direct:
        def at(U):
            taps=A.row(K,ts,tuple(u+U*v for u,v in zip(r0,r1)))
            return (sum(t**5*tt for t,tt in zip(ts,taps))-s**6/6-U*L6(s),
                    primitive(taps)+U*m*taps[-1]-U*value)
        f,g,h=(at(K(u)) for u in (0,1,-1))
        assert g[0]+h[0]==2*f[0]
        W=(f[0],(g[0]-h[0])/2)
        Z=(f[1],(g[1]-h[1])/2,(g[1]+h[1])/2-f[1])
        return A.syl(K,R(list(W)),R(list(Z)),1,2)
    T0,T1=(A.row(K,ts,r) for r in (r0,r1))
    W=(sum(t**5*tt for t,tt in zip(ts,T0))-s**6/6,
       sum(t**5*tt for t,tt in zip(ts,T1))-L6(s))
    Z=(primitive(T0),primitive(T1)+T0[-1]*m-value,T1[-1]*m)
    return A.syl(K,R(list(W)),R(list(Z)),1,2)

def exterior_after_c(K,R,info,ctx):
    x,nt,_,H,K1,L4,L5,_,_=info
    Q,ts,v,lv,kv,_=ctx
    one=K(1)
    card=tuple(prod((x-u)*(K(1)/(t-u)) for u in ts if u!=t) for t in ts)
    L=tuple(sum(Q(w[i])*d for w,d in zip(card,lv)) for i in range(4))
    K0=tuple(sum(Q(w[i])*d for w,d in zip(card,kv)) for i in range(4))
    if direct:
        hull=x*prod(x-t for t in ts)
        j=tuple(L[i]+Q(hull[4]*L5[i]+hull[3]*L4[i]+(hull[2] if i==0 else K(0)))
                for i in range(4))
    else:
        S1=sum(ts); S2=sum(prod(v) for v in combinations(ts,2))
        S3=sum(prod(v) for v in combinations(ts,3))
        j=tuple(L[i]-Q(S1*L5[i])+Q(S2*L4[i])-Q(S3 if i==0 else K(0))
                for i in range(4))
    G=A.row(K,ts,(K(0),K(1),L4,L5))
    M=K1-H
    g=tuple(K0[i]-Q(M[i-1] if i else K(0))-
            sum(d*Q((t-one)*(t*w[i]-(w[i-1] if i else K(0)))) for t,d,w in zip(ts,v,G))
            for i in range(4))
    J=O.quotient_linear(Q,j,Q(1)); G=O.quotient_linear(Q,g,Q(1))
    return O.qnorm(K,O.subdet(Q,O.expansion(Q,J,G,2,2)))

for p in (202751,202987):
    A.p=p; O.p=p
    labels=E.set_prime(p,direct)
    RR.init(E,p,(0,1))
    for mode in range(3):
        n=m=0; prod0=prod1=guard=1
        for a0,b0 in permutations(labels,2):
            for K,R,zeta,d0 in C.field_cases(p,a0,b0):
                a,b=K(a0)/zeta,K(b0)/zeta
                S0=C.scaled_initial(K,R,a,b,mode)
                ghost=first_outside(K,S0)
                n+=d0
                for c0 in labels:
                    if c0 in (a0,b0):continue
                    t=K(c0)/zeta
                    m+=d0
                    det0=exterior_before_c(K,R,t,S0,ghost)
                    ctx=C.third_lift(K,R,t,S0)
                    det1=exterior_after_c(K,R,S0,ctx)
                    assert all(v!=K(0) for v in (det0,det1,ctx[-1]))
                    prod0=prod0*A.norm(det0,d0)%p
                    prod1=prod1*A.norm(det1,d0)%p
                    guard=guard*A.norm(ctx[-1],d0)%p
        assert (n,m)==(60,240) and all((prod0,guard,prod1))
        print(p,mode,'initial/third clock placements',n,m,
              'before-third/third-pivot/after-third norms',prod0,guard,prod1,flush=True)

