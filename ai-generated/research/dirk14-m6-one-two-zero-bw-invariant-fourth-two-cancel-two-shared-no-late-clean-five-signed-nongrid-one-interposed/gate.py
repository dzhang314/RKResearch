#!/usr/bin/env python3
"""Exact padded divided equations for a single interposed raw head.
Uses only manifest-pinned definitions from the preceding paired contact.
"""
from ast import parse,Module,For
from pathlib import Path
from hashlib import sha256
from itertools import permutations,combinations
from math import prod
from os import environ,pathsep
from sys import argv
from types import ModuleType
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(s).resolve() for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
name,digest=(here/"PINNED.tsv").read_text().splitlines()[1].split("\t")
parent=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
            sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
src=parent/"gate.py"
m=parse(src.read_text(),filename=str(src))
assert isinstance(m.body[-1],For) and not any(isinstance(n,For) for n in m.body[:-1])
B=ModuleType("paid_pair")
B.__file__=str(src)
exec(compile(Module(body=m.body[:-1],type_ignores=m.type_ignores),str(src),"exec"),B.__dict__)
A,E,RR,M=B.A,B.E,B.RR,B.M
assert B.direct==direct==A.direct

def polys(K,R,ts,ds):
    x,G,(H,K1,K2),(L4,L5,L6)=M.measured(K,R,ts,ds)
    g=A.row(K,ts,(K(0),K(1),L4,L5))
    G2=K2-x*K1-sum(t*(t-x)*d*u for d,t,u in zip(ds,ts,g))
    P4=prod(x-t for t in ts)
    q5=x*P4
    if direct:
        Iq=R([K(0)]+[q5[i]/K(i+1) for i in range(q5.degree()+1)])
        J=A.interp(ts,tuple(-Iq(t)/d for t,d in zip(ts,ds)),x)
    else:
        e1,e2,e3=(sum(prod(v) for v in combinations(ts,k)) for k in (1,2,3))
        J=L6-e1*L5+e2*L4-e3
    S1=B.leading(K,ts,tuple(d/t for t,d in zip(ts,ds)))
    S2=B.leading(K,ts,ds)
    C1,C2=G-S1*J,G2-S2*J
    assert C1.degree()==C2.degree()==3
    L,U=C1,C2
    lp=tuple(L**i for i in range(5))
    up=tuple(U**i for i in range(5))
    def Hom(f,h=3):
        assert f.degree()<=h
        return sum(f[i]*lp[h-i]*up[i] for i in range(f.degree()+1))
    if not direct:
        def DivDiff(f,h=3):
            return sum(f[i]*sum(lp[h-j]*up[j]*x**(i-1-j) for j in range(i))
                       for i in range(1,f.degree()+1))
        P=P4*DivDiff(J)-J*DivDiff(P4)
        Q=DivDiff(C2)-U*DivDiff(C1,2)+Hom(G)
    else:
        # Independent construction: divide the homogeneous numerators by
        # U-xL exactly, using its unit leading coefficient.
        w=U-x*L
        invw=w[w.degree()].inverse()
        def divide(f):
            out=R(0)
            while f and f.degree()>=w.degree():
                k=f.degree()-w.degree()
                term=f[f.degree()]*invw*(x**k)
                out=out+term
                f=f-term*w
            assert not f
            return out
        P=divide(P4*Hom(J,4)-J*Hom(P4,4))
        Q=divide(Hom(C2,4)-x*Hom(C1,4)+w*S1*Hom(J))
    assert P.degree()<=12 and Q.degree()<=11
    return P,Q

def unit(x):
    return RR.gcd(x.a,RR.M)==(1,)

def direct_fallback(K,S,T,m,n):
    assert direct
    z=K(0)
    f=tuple(S[i] for i in range(m,-1,-1))
    g=tuple(T[i] for i in range(n,-1,-1))
    A0=[list((z,)*i+f+(z,)*(n-1-i)) for i in range(n)]
    A0.extend(list((z,)*i+g+(z,)*(m-1-i)) for i in range(m))
    det=K(1)
    for i in range(m+n):
        piv=next((j for j in range(i,m+n) if unit(A0[j][i])),None)
        if piv is None:
            # At most three square-free factors; each nonzero column
            # polynomial forbids at most (m+n-i-1) base-field values.
            # A unit is found if the determinant is a unit.
            for t in range(1,3*(m+n)+2):
                ts=tuple(K(t)**(j-i) for j in range(i,m+n))
                head=sum(f*A0[j][i] for j,f in enumerate(ts,i))
                if unit(head):
                    A0[i]=[sum(f*A0[j][k] for j,f in enumerate(ts,i)) for k in range(m+n)]
                    break
            else:raise AssertionError("determinant has a zero component")
        elif piv!=i:A0[i],A0[piv],det=A0[piv],A0[i],-det
        w=A0[i][i]
        v=w.inverse()
        det*=w
        for j in range(i+1,m+n):
            u=A0[j][i]*v
            for k in range(i+1,m+n):A0[j][k]-=u*A0[i][k]
    return det

def det(K,S,T):
    if not direct:return A.syl(K,S,T,12,11)
    assert S.degree()==12 and T and unit(S[12])
    # With full first degree, padding the second multiplies the
    # unpadded resultant by lc(S)^(11-deg(T)).
    acc=S[12]**(11-T.degree())
    f,g=S,T
    while g.degree()>0:
        m,n=f.degree(),g.degree()
        if not unit(g[n]):return direct_fallback(K,S,T,12,11)
        r=f.rem(g)
        if not r:return K(0)
        acc=acc*((-1)**(m*n))*g[n]**(m-r.degree())
        f,g=g,r
    assert g
    return acc*g[0]**f.degree()

for p in (1237,202751,202987):
    labels=E.set_prime(p,direct)
    A.p=p;RR.init(E,p,(0,1))
    n=0;norm=1
    for a,b,c,r in permutations(labels,4):
        comp,u,v=M.opening_complement(a,b,c,r)
        for K,R,ts,ds,deg in M.openings(a,b,c,r,comp):
            P,Q=polys(K,R,ts,ds)
            assert P.degree()==12 and Q.degree()==9
            d=det(K,P,Q)
            assert d!=K(0)
            norm=norm*A.norm(d,deg)%p
            n+=deg
    assert n==1080 and norm
    print(p,"360 ordered quartets, 1080 algebraic nonfamily roots; degrees 12/9;",
          "padded (12,11) interposed determinant norm",norm)
