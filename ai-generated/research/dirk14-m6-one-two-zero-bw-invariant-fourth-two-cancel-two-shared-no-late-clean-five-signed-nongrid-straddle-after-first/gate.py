#!/usr/bin/env python3
"""Exact fifth and sixth-source straddle recess elimination.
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

def coeffs(K,R,ts,ys):
    n=len(ts)
    G=[[t**i for i in range(n)]+[v] for t,v in zip(ts,ys)]
    for j in range(n):
        i=next(i for i in range(j,n) if G[i][j]!=K(0))
        G[i],G[j]=G[j],G[i]
        k=G[j][j].inverse()
        G[j]=[k*v for v in G[j]]
        for i in range(n):
            if i==j:continue
            k=G[i][j]
            G[i]=[x-k*y for x,y in zip(G[i],G[j])]
    assert all(G[i][j]==K(int(i==j)) for i in range(n) for j in range(n))
    return R([row[-1] for row in G])

def gate(K,R,ts,ds,s,data):
    x,G,(H,K1,K2),(L4,L5,L6)=data
    P4=prod(x-t for t in ts)
    q5=x*P4
    q6=q5*(x-s)
    const=(s*s/2,s**3/3,s**4/4,s**5/5,s**6/6)
    slope=(K(0),K(1),L4(s),L5(s),L6(s))
    def ipoly(f):
        return R([K(0)]+[f[k]/K(k+1) for k in range(f.degree()+1)])
    Iq=ipoly(q6)
    assert Iq(s)!=K(0)
    if not direct:
        g=A.row(K,ts,(K(0),K(1),L4,L5))
        m=A.row(K,ts,tuple(x**(k+1)*(K(1)/K(k+1)) for k in range(1,5)))
        e=A.row(K,ts,tuple(x**k for k in range(1,5)))
        E0=sum(d*u for d,u in zip(ds,e))
        M0=sum(d*u for d,u in zip(ds,m))
        M1=sum((t-x)*d*u for t,d,u in zip(ts,ds,m))
        V=sum(d*u for d,u in zip(ds,g))
        S1=B.leading(K,ts,tuple(d/t for t,d in zip(ts,ds)))
        h=A.interp(ts+(s,),tuple(-Iq(t)/d for t,d in zip(ts,ds))+(K(0),),x)
        T=A.row(K,ts+(s,),tuple(a+b*x for a,b in zip(const,slope)))
        Ws=tuple(sum(d*t**j*u for d,t,u in zip(ds,ts,T))+x*s**j*T[-1]-x*P(s)
                 for j,P in enumerate((H,K1,K2)))
        assert all(w.degree()<=2 for w in Ws)
        W=tuple(tuple(w[i] for i in range(3)) for w in Ws)
    else:
        Z=coeffs(K,R,ts,tuple(d/t for t,d in zip(ts,ds)))
        C=coeffs(K,R,ts,ds)
        S1=Z[3]
        E0=x*Z
        M0=ipoly(E0)
        M1=ipoly(x*C)-x*M0
        V=Z[1]+Z[2]*L4+Z[3]*L5
        h=coeffs(K,R,ts+(s,),tuple(-Iq(t)/d for t,d in zip(ts,ds))+(K(0),))
        T0,T1=A.row(K,ts+(s,),const),A.row(K,ts+(s,),slope)
        W=tuple((sum(d*t**j*u for d,t,u in zip(ds,ts,T0)),
                 sum(d*t**j*u for d,t,u in zip(ds,ts,T1))+s**j*T0[-1]-P(s),
                 s**j*T1[-1]) for j,P in enumerate((H,K1,K2)))
    assert S1!=K(0) and h.degree()<=4 and h(s)==K(0)
    if direct:assert S1.inverse()*S1==1
    assert all(d*h(t)==-Iq(t) for t,d in zip(ts,ds))
    k=P4*(Iq(s)/P4(s))
    w0,w1,w2=(w[0]*h*h+w[1]*h*k+w[2]*k*k for w in W)
    R0,R1,R2=(b-s*a for a,b in zip(W[0],W[1]))
    S0,S_1,S2=(b-s*a for a,b in zip(W[1],W[2]))
    assert R2==S2==K(0)
    Rh=R0*h+R1*k
    Sh=S0*h+S_1*k
    Y=Sh-x*Rh
    C=(k*(K(1)/s)-(E0(s)/s)*h)*(K(1)/P4(s))
    F=S1*(w1-x*w0)-C*Y
    Nd=E0*Y+q5*S1*Rh
    J=Rh*(M1*Y-Nd*G)+Y*(Nd*(H-V)-M0*Y)
    assert F.degree()<=9 and J.degree()<=16
    return F,J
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
    if not direct:return A.syl(K,S,T,9,16)
    assert S.degree()==9 and T and unit(S[9])
    # With full first degree, padding the second multiplies the
    # unpadded resultant by lc(S)^(16-deg(T)).
    acc=S[9]**(16-T.degree())
    f,g=S,T
    while g.degree()>0:
        m,n=f.degree(),g.degree()
        if not unit(g[n]):return direct_fallback(K,S,T,9,16)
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
        comp,v,w=M.opening_complement(a,b,c,r)
        for K,R,ts,ds,deg in M.openings(a,b,c,r,comp):
            data=M.measured(K,R,ts,ds)
            for s in labels:
                if s in (a,b,c,r):continue
                P,Q=gate(K,R,ts,ds,K(s),data)
                assert P.degree()==9 and Q.degree() in (13,14)
                d=det(K,P,Q)
                assert d!=K(0)
                norm=norm*A.norm(d,deg)%p
                n+=deg
    assert n==2160 and norm
    print(p,"720 fixed fifth placements, 2160 algebraic contacts;",
          "padded (9,16) after-first straddle norm",norm)
