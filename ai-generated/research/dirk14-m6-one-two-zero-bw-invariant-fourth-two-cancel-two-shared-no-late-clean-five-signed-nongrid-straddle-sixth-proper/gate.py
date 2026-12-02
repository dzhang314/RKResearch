#!/usr/bin/env python3
from ast import parse,Module,For
from pathlib import Path
from hashlib import sha256
from itertools import permutations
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
Q=ModuleType("paid_quartic")
Q.__file__=str(src)
exec(compile(Module(body=m.body[:-1],type_ignores=m.type_ignores),str(src),"exec"),Q.__dict__)
A,E,RR,M=Q.A,Q.E,Q.RR,Q.M
assert Q.direct==direct==A.direct

def sixth_primitive(K,R,ts,ds,s,x,P4):
    q6=x*(x-s)*P4
    iq=R([K(0)]+[q6[i]/K(i+1) for i in range(q6.degree()+1)])
    assert iq(s)!=K(0)
    marks=ts+(s,)
    vals=tuple(-iq(t)/d for t,d in zip(ts,ds))+(K(0),)
    h=Q.coeffs(K,R,marks,vals) if direct else A.interp(marks,vals,x)
    k=iq(s)/P4(s)*P4
    assert h.degree()<=4 and k.degree()==4
    return q6,iq,h,k

def fifth(K,R,ts,ds,s,x,Ks,Ls):
    l4,l5,l6=Ls
    const=(s*s/2,s**3/3,s**4/4,s**5/5,s**6/6)
    slope=(K(0),K(1),l4(s),l5(s),l6(s))
    if direct:
        t0=A.row(K,ts+(s,),const)
        t1=A.row(K,ts+(s,),slope)
        w=tuple(R([sum(d*t**j*u for d,t,u in zip(ds,ts,t0)),
                   sum(d*t**j*u for d,t,u in zip(ds,ts,t1))+s**j*t0[-1]-P(s),
                   s**j*t1[-1]]) for j,P in enumerate(Ks))
    else:
        taps=A.row(K,ts+(s,),tuple(a+x*b for a,b in zip(const,slope)))
        w=tuple(sum(d*t**j*u for d,t,u in zip(ds,ts,taps))+x*s**j*taps[-1]-x*P(s)
                for j,P in enumerate(Ks))
    assert all(t.degree()<=2 for t in w)
    return w

def sixth(K,R,ts,ds,s,t,data):
    X,_,_,_,_,P4,_,_,Ks,Ls=data
    q6,iq,h,k=sixth_primitive(K,R,ts,ds,s,X,P4)
    assert q6(t)!=K(0)
    d0=iq(t)/q6(t)
    d1=(X*h(t)-k(t))*(K(1)/q6(t))
    ns=ts+(s,)
    W=fifth(K,R,ts,ds,s,X,Ks,Ls)
    m=A.row(K,ns,tuple(t**(j+1)/K(j+1) for j in range(1,6)))
    g=A.row(K,ns,(K(0),K(1),*(l(t) for l in Ls)))
    e=A.row(K,ns,tuple(t**j for j in range(1,6)))
    A0,B0=[],[]
    if not direct:
        def read(taps,j):
            z=[r**(j-1)*(r-t)*q for r,q in zip(ns,taps)]
            return R([sum(d*v for d,v in zip(ds,z)),z[-1]])
        for j in (1,2):
            a,b,c=(read(f,j) for f in (m,g,e))
            A0.append(a-d0*c)
            B0.append(X*(b-(Ks[j](t)-t*Ks[j-1](t)))-d1*c
                      +(P4(t)/P4(s))*(t*W[j-1]-W[j]))
    else:
        D=tuple(R(d) for d in ds)+(X,)
        # Constant and homogeneous coefficients of the actual signed residual,
        # after the original own diagonal is removed. No solve in unknown U.
        I=K(1)/P4(s)
        A0=[sum(d*r**j*(r-t)*(a-d0*b) for r,a,b,d in zip(ns,m,e,D))
            for j in (0,1)]
        B0=[sum(d*r**j*(r-t)*(X*a-d1*b) for r,a,b,d in zip(ns,g,e,D))
            -X*(Ks[j+1](t)-t*Ks[j](t))
            +(P4(t)*I)*(t*W[j]-W[j+1]) for j in (0,1)]
    assert all(a.degree()<=1 for a in A0) and all(b.degree()<=2 for b in B0)
    return A0[0]*B0[1]-A0[1]*B0[0]

for p in (202751,202987):
    labels=E.set_prime(p,direct)
    A.p=p; RR.init(E,p,(0,1))
    n=0; norm=1
    for a,b,c,r in permutations(labels,4):
        comp,_,_=M.opening_complement(a,b,c,r)
        for K,R,ts,ds,deg in M.openings(a,b,c,r,comp):
            data=Q.early(K,R,ts,ds)
            s,t=(l for l in labels if l not in (a,b,c,r))
            for s0,t0 in ((s,t),(t,s)):
                _,_,Pi,_,_=Q.quartic(K,R,ts,ds,K(s0),data)
                T=sixth(K,R,ts,ds,K(s0),K(t0),data)
                assert Pi.degree()==4 and T.degree()==2
                d=Q.det(K,R,Pi,T,4,3)
                assert d!=K(0)
                if direct:assert d==A.syl(K,Pi,T,4,3)
                norm=norm*A.norm(d,deg)%p
                n+=deg
    assert n==2160 and norm
    print(p,n,"actual sixth proper placements; original (4,3) determinant norm",norm)
