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

def head(K,R,ts,ds,s,data,Pi):
    x,_,_,_,_,P4,_,_,Ks,Ls=data
    q6,iq,h,k=sixth_primitive(K,R,ts,ds,s,x,P4)
    W=fifth(K,R,ts,ds,s,x,Ks,Ls)
    g=A.row(K,ts+(s,),(K(0),K(1),*Ls))
    h2,hk,k2=h*h,h*k,k*k
    scale=P4(s)
    if not direct:
        j=1
        M0=Ks[j]-x*Ks[j-1]-sum((t-x)*t**(j-1)*d*e for t,d,e in zip(ts,ds,g))
        M1=(s-x)*s**(j-1)*g[-1]
        w=tuple(h2*q[0]+hk*q[1]+k2*q[2] for q in W)
        T=k*scale*(h*M0-k*M1)+P4*(w[1]-x*w[0])
        F=sum(Pi[j]*k**j*h**(4-j) for j in range(5))
    else:
        marks=ts+(s,)
        ds0=tuple(h*d for d in ds)+(k,)
        G=h*(Ks[1]-x*Ks[0])-sum((t-x)*d*q for t,d,q in zip(marks,ds0,g))
        def hom(f,n):
            assert f.degree()<=n
            w=R(0)
            for j in range(n,-1,-1):w=w*k+f[j]*h**(n-j)
            return w
        T=k*scale*G+P4*(hom(W[1],2)-x*hom(W[0],2))
        F=hom(Pi,4)
    assert F.degree()==16 and T.degree()<=13
    return F,T

for p in (202751,202987):
    labels=E.set_prime(p,direct)
    A.p=p; RR.init(E,p,(0,1))
    n=0; norm=1
    for a,b,c,r in permutations(labels,4):
        comp,_,_=M.opening_complement(a,b,c,r)
        for K,R,ts,ds,deg in M.openings(a,b,c,r,comp):
            data=Q.early(K,R,ts,ds)
            for s in labels:
                if s in (a,b,c,r):continue
                sK=K(s)
                _,_,Pi,_,_=Q.quartic(K,R,ts,ds,sK,data)
                F,T=head(K,R,ts,ds,sK,data,Pi)
                assert T.degree()==13
                d=Q.det(K,R,F,T,16,13)
                assert d!=K(0)
                norm=norm*A.norm(d,deg)%p
                n+=deg
    assert n==2160 and norm
    print(p,n,"actual fifth placements; post-fifth first head (16,13) determinant norm",norm)
